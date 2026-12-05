/-
Authors: Jesús Illescas-Fiorito
-/

import BanLat.ComplexBanachLattice.FunctionalCalculus
import BanLat.Examples.Lp.Complex
import BanLat.FunctionalCalculus
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Functional calculus on `Lp ℝ p μ` and `Lp ℂ p μ`

For `0 < p ≤ ∞`, the positively homogeneous functional calculus on real and complex
`Lp` spaces is computed pointwise almost everywhere and preserves membership in
every other `Lp` space shared by the inputs.
-/

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory.Lp

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {p q : ℝ≥0∞} [Fact (0 < p)] {n : ℕ}

/-! ### Functional calculus on `Lp ℝ p μ` -/

omit [Fact (0 < p)] in
/-- Pointwise composition with a positively homogeneous function belongs to `Lp`. -/
private lemma posHom_comp_memLp (x : Fin n → Lp ℝ p μ) (f : posHomFunctions n) :
    MemLp (fun ω ↦ f (fun i ↦ x i ω)) p μ := by
  have hx : MemLp (fun ω i ↦ x i ω) p μ := MemLp.of_eval fun i ↦ Lp.memLp (x i)
  apply MemLp.of_le_mul (c := ‖f‖) hx
  · exact f.1.continuous.comp_aestronglyMeasurable hx.aestronglyMeasurable
  · exact ae_of_all μ fun ω ↦
      (PosHomFunction.norm_apply_le_norm_mul_norm f (fun i ↦ x i ω)).trans_eq
        (mul_comm _ _)

/-- Pointwise composition defines a real vector lattice homomorphism into `Lp`. -/
private noncomputable def pointwiseFunctionalCalculus (x : Fin n → Lp ℝ p μ) :
    VecLatHom (posHomFunctions n) (Lp ℝ p μ) where
  toFun f := (posHom_comp_memLp x f).toLp (fun ω ↦ f (fun i ↦ x i ω))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl

/-- The positively homogeneous functional calculus on `Lp ℝ p μ` is computed pointwise
almost everywhere. -/
theorem functionalCalculus_coeFn (x : Fin n → Lp ℝ p μ) (f : posHomFunctions n) :
    (PosHomFunction.functionalCalculus x f : Lp ℝ p μ) =ᵐ[μ]
      fun ω ↦ f (fun i ↦ x i ω) := by
  let V := pointwiseFunctionalCalculus x
  have hV : ∀ i, V (PosHomFunction.coordinate i) = x i :=
    fun i ↦ toLp_coeFn (x i) (Lp.memLp (x i))
  rw [← PosHomFunction.eq_functionalCalculus_of_map_coordinate x V hV]
  exact MemLp.coeFn_toLp (posHom_comp_memLp x f)

/-- Real positively homogeneous functional calculus belongs to `Lp ℝ q μ` whenever
all its inputs do. -/
theorem functionalCalculus_memLp (x : Fin n → Lp ℝ p μ)
    (hx : ∀ i, MemLp (x i) q μ) (f : posHomFunctions n) :
    MemLp (PosHomFunction.functionalCalculus x f) q μ := by
  have htuple : MemLp (fun ω i ↦ x i ω) q μ := MemLp.of_eval hx
  have hcomp : MemLp (fun ω ↦ f (fun i ↦ x i ω)) q μ :=
    MemLp.of_le_mul htuple (f.1.continuous.comp_aestronglyMeasurable
      htuple.aestronglyMeasurable) (ae_of_all μ fun ω ↦
        (PosHomFunction.norm_apply_le_norm_mul_norm f (fun i ↦ x i ω)).trans_eq
          (mul_comm _ _))
  exact MemLp.ae_eq (functionalCalculus_coeFn x f).symm hcomp

/-! ### Functional calculus on `Lp ℂ p μ` -/

omit [Fact (0 < p)] in
/-- Pointwise composition with a complex positively homogeneous function belongs to `Lp`. -/
private lemma complexPosHom_comp_memLp (x : Fin n → Lp ℂ p μ)
    (f : complexPosHomFunctions n) : MemLp (fun ω ↦ f (fun i ↦ x i ω)) p μ := by
  have hx : MemLp (fun ω i ↦ x i ω) p μ := MemLp.of_eval fun i ↦ Lp.memLp (x i)
  apply MemLp.of_le_mul (c := ‖f‖) hx
  · exact f.1.continuous.comp_aestronglyMeasurable hx.aestronglyMeasurable
  · exact ae_of_all μ fun ω ↦
      (ComplexPosHomFunction.norm_apply_le_norm_mul_norm f (fun i ↦ x i ω)).trans_eq
        (mul_comm _ _)

/-- Pointwise composition defines a complex vector lattice homomorphism into `Lp`. -/
private noncomputable def pointwiseComplexFunctionalCalculus (x : Fin n → Lp ℂ p μ) :
    ComplexVecLatHom (complexPosHomFunctions n) (Lp ℂ p μ) where
  toFun f := (complexPosHom_comp_memLp x f).toLp (fun ω ↦ f (fun i ↦ x i ω))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_modulus' f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (complexPosHom_comp_memLp x (|f|_ℂ)),
      MemLp.coeFn_toLp (complexPosHom_comp_memLp x f),
      modulus_coeFn ((complexPosHom_comp_memLp x f).toLp _)] with ω hmod hf hpointwise
    change ((complexPosHom_comp_memLp x (|f|_ℂ)).toLp _) ω =
      ((|((complexPosHom_comp_memLp x f).toLp _)|_ℂ : Lp ℂ p μ)) ω
    rw [hmod, hpointwise, hf]
    simpa only [ContinuousMap.modulus_apply] using
      congrArg (fun g : C(Fin n → ℂ, ℂ) ↦ g (fun i ↦ x i ω))
        ((complexPosHomFunctions n).coe_modulus f)

/-- The positively homogeneous functional calculus on `Lp ℂ p μ` is computed pointwise
almost everywhere. -/
theorem complexFunctionalCalculus_coeFn (x : Fin n → Lp ℂ p μ)
    (f : complexPosHomFunctions n) :
    (ComplexPosHomFunction.functionalCalculus x f : Lp ℂ p μ) =ᵐ[μ]
      fun ω ↦ f (fun i ↦ x i ω) := by
  let V := pointwiseComplexFunctionalCalculus x
  have hV : ∀ i, V (ComplexPosHomFunction.coordinate i) = x i := by
    intro i
    exact toLp_coeFn (x i) (Lp.memLp (x i))
  rw [← ComplexPosHomFunction.eq_functionalCalculus_of_map_coordinate x V hV]
  exact MemLp.coeFn_toLp (complexPosHom_comp_memLp x f)

/-- Complex positively homogeneous functional calculus belongs to `Lp ℂ q μ` whenever
all its inputs do. -/
theorem complexFunctionalCalculus_memLp (x : Fin n → Lp ℂ p μ)
    (hx : ∀ i, MemLp (x i) q μ) (f : complexPosHomFunctions n) :
    MemLp (ComplexPosHomFunction.functionalCalculus x f) q μ := by
  have htuple : MemLp (fun ω i ↦ x i ω) q μ := MemLp.of_eval hx
  have hcomp : MemLp (fun ω ↦ f (fun i ↦ x i ω)) q μ :=
    MemLp.of_le_mul htuple (f.1.continuous.comp_aestronglyMeasurable
      htuple.aestronglyMeasurable) (ae_of_all μ fun ω ↦
        (ComplexPosHomFunction.norm_apply_le_norm_mul_norm f (fun i ↦ x i ω)).trans_eq
          (mul_comm _ _))
  exact MemLp.ae_eq (complexFunctionalCalculus_coeFn x f).symm hcomp

end MeasureTheory.Lp
