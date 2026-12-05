/-
Authors: Jesús Illescas-Fiorito
-/

import BanLat.ComplexBanachLattice.Modulus.Basic
import BanLat.Examples.Lp.Basic
import BanLat.QuasiNormed.Maps.Isometry

/-!
# Complex `Lp` spaces as Banach and quasi-Banach complex Banach lattices

This file proves that:
* `selfAdjoint (Lp ℂ p μ)` identifies with `Lp ℝ p μ` as a real vector lattice.
* For `0 < p ≤ ∞`, `Lp ℂ p μ` is a uniformly complete complex vector lattice.
* For `0 < p ≤ ∞`, `Lp ℂ p μ` is a complex quasi-Banach lattice.
* For `1 ≤ p ≤ ∞`, `Lp ℂ p μ` is a complex Banach lattice.
* For `0 < p ≤ ∞`, its lattice modulus agrees almost everywhere with the pointwise modulus.
-/

open MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ENNReal}

namespace MeasureTheory.Lp

/-! ### Star-module structure -/

/-- Pointwise conjugation preserves addition on `Lp ℂ p μ`. -/
noncomputable instance instStarAddMonoidComplex : StarAddMonoid (Lp ℂ p μ) := by
  exact
    { star_add := fun f g ↦ Lp.ext <|
        (coeFn_star (f + g)).trans <|
          ((coeFn_add f g).fun_comp star).trans <|
            Filter.EventuallyEq.trans
              (Filter.Eventually.of_forall fun x ↦ star_add (f x) (g x)) <|
              ((coeFn_star f).add (coeFn_star g)).symm.trans
                (coeFn_add (star f) (star g)).symm }

/-- Pointwise conjugation is compatible with complex scalar multiplication on `Lp ℂ p μ`. -/
instance instStarModuleComplex : StarModule ℂ (Lp ℂ p μ) := by
  exact ⟨fun c f ↦ Lp.ext <|
    (coeFn_star (c • f)).trans <|
      ((coeFn_smul c f).fun_comp star).trans <|
        Filter.EventuallyEq.trans
          (Filter.Eventually.of_forall fun x ↦ star_smul c (f x)) <|
            ((coeFn_star f).fun_comp (star c • ·)).symm.trans
              (coeFn_smul (star c) (star f)).symm⟩

/-- Pointwise conjugation commutes with real scalar multiplication on `Lp ℂ p μ`. -/
instance instStarModuleReal : StarModule ℝ (Lp ℂ p μ) := by
  exact ⟨fun r f ↦ Lp.ext <|
    (coeFn_star (r • f)).trans <|
      ((coeFn_smul r f).fun_comp star).trans <|
        Filter.EventuallyEq.trans
          (Filter.Eventually.of_forall fun x ↦ star_smul r (f x)) <|
            ((coeFn_star f).fun_comp (star r • ·)).symm.trans
              (coeFn_smul (star r) (star f)).symm⟩

/-! ### The self-adjoint part of `Lp ℂ p μ` as a real vector lattice -/

/-- A self-adjoint element of `Lp ℂ p μ` is the inclusion of its real part. -/
private lemma compLp_ofReal_re (f : selfAdjoint (Lp ℂ p μ)) :
    Complex.ofRealCLM.compLp (Complex.reCLM.compLp (f : Lp ℂ p μ)) = (f : Lp ℂ p μ) := by
  apply Lp.ext
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (Complex.reCLM.compLp (f : Lp ℂ p μ)),
    Complex.reCLM.coeFn_compLp (f : Lp ℂ p μ), coeFn_star (f : Lp ℂ p μ)]
    with x hofReal hre hstar
  exact hofReal.trans ((congrArg (fun r : ℝ ↦ (r : ℂ)) hre).trans
    (Complex.conj_eq_iff_re.mp (hstar.symm.trans
      (congrArg (fun g : Lp ℂ p μ ↦ g x) f.property.star_eq))))

/-- The inclusion of an element of `Lp ℝ p μ` into `Lp ℂ p μ` is fixed by conjugation. -/
private lemma star_compLp_ofReal (f : Lp ℝ p μ) :
    star (Complex.ofRealCLM.compLp f) = Complex.ofRealCLM.compLp f := by
  exact Lp.ext <| (coeFn_star _).trans <|
    ((Complex.ofRealCLM.coeFn_compLp' f).fun_comp star).trans <|
      Filter.EventuallyEq.trans
        (Filter.Eventually.of_forall fun x ↦ Complex.conj_ofReal (f x))
        (Complex.ofRealCLM.coeFn_compLp' f).symm

/-- Taking the real part of the inclusion of `Lp ℝ p μ` into `Lp ℂ p μ` recovers each element. -/
private lemma compLp_re_ofReal (f : Lp ℝ p μ) :
    Complex.reCLM.compLp (Complex.ofRealCLM.compLp f) = f := by
  exact Lp.ext <| (Complex.reCLM.coeFn_compLp' _).trans
    ((Complex.ofRealCLM.coeFn_compLp' f).fun_comp Complex.re)

/-- The self-adjoint part of `Lp ℂ p μ` is linearly equivalent to `Lp ℝ p μ`. -/
noncomputable def selfAdjointRealLinearEquiv :
    selfAdjoint (Lp ℂ p μ) ≃ₗ[ℝ] Lp ℝ p μ := by
  exact
    { (Complex.reCLM.compLpₗ p μ).comp (selfAdjoint.submodule ℝ (Lp ℂ p μ)).subtype with
      invFun := fun f ↦ ⟨Complex.ofRealCLM.compLp f, star_compLp_ofReal f⟩
      left_inv := fun f ↦ Subtype.ext (compLp_ofReal_re f)
      right_inv := compLp_re_ofReal }

/-- The self-adjoint equivalence takes the real part of an element of `Lp ℂ p μ`. -/
@[simp]
theorem selfAdjointRealLinearEquiv_apply (f : selfAdjoint (Lp ℂ p μ)) :
    selfAdjointRealLinearEquiv f = Complex.reCLM.compLp (f : Lp ℂ p μ) := by
  rfl

/-- The inverse self-adjoint equivalence includes `Lp ℝ p μ` into `Lp ℂ p μ`. -/
@[simp]
theorem selfAdjointRealLinearEquiv_symm_apply_coe (f : Lp ℝ p μ) :
    ((selfAdjointRealLinearEquiv.symm f : selfAdjoint (Lp ℂ p μ)) : Lp ℂ p μ) =
      Complex.ofRealCLM.compLp f := by
  rfl

/-- The self-adjoint part of `Lp ℂ p μ` inherits the lattice structure of `Lp ℝ p μ`. -/
noncomputable instance instLatticeSelfAdjoint :
    Lattice (selfAdjoint (Lp ℂ p μ)) := by
  exact selfAdjointRealLinearEquiv.toEquiv.lattice

/-- Addition on `selfAdjoint (Lp ℂ p μ)` respects the order. -/
instance instIsOrderedAddMonoidSelfAdjoint :
    IsOrderedAddMonoid (selfAdjoint (Lp ℂ p μ)) := by
  exact Function.Injective.isOrderedAddMonoid selfAdjointRealLinearEquiv
    selfAdjointRealLinearEquiv.map_add Iff.rfl

/-- The transported order makes `selfAdjoint (Lp ℂ p μ)` a real vector lattice. -/
noncomputable instance instVectorLatticeSelfAdjoint :
    VectorLattice (selfAdjoint (Lp ℂ p μ)) := by
  exact
    { toModule := inferInstance
      smul_le_smul_of_nonneg_left := fun r hr f g hfg ↦
        (selfAdjointRealLinearEquiv.map_smul r f).le.trans
          ((smul_le_smul_of_nonneg_left
            (show selfAdjointRealLinearEquiv f ≤ selfAdjointRealLinearEquiv g from hfg)
            hr).trans (selfAdjointRealLinearEquiv.map_smul r g).symm.le) }

/-! ### Uniform completeness -/

/-- For `0 < p`, the self-adjoint part of `Lp ℂ p μ` is uniformly complete. -/
instance instIsUniformlyCompleteSelfAdjoint [Fact (0 < p)] :
    IsUniformlyCompleteVectorLattice (selfAdjoint (Lp ℂ p μ)) := by
  let e : VecLatEquiv (selfAdjoint (Lp ℂ p μ)) (Lp ℝ p μ) :=
    { selfAdjointRealLinearEquiv with
      map_sup' := fun _ _ ↦ selfAdjointRealLinearEquiv.apply_symm_apply _
      map_inf' := fun _ _ ↦ selfAdjointRealLinearEquiv.apply_symm_apply _ }
  exact e.symm.isUniformlyCompleteVectorLattice

/-- For `0 < p`, `Lp ℂ p μ` is a complex vector lattice. -/
noncomputable instance instComplexVectorLattice [Fact (0 < p)] :
    ComplexVectorLattice (Lp ℂ p μ) := by
  exact ComplexVectorLattice.ofSelfAdjointUniformlyCompleteVectorLattice (fun _ _ ↦ rfl)

/-! ### Complex quasi-Banach lattice structure -/

/-- The equivalence from `selfAdjoint (Lp ℂ p μ)` to `Lp ℝ p μ` preserves norms. -/
theorem norm_selfAdjointRealLinearEquiv (f : selfAdjoint (Lp ℂ p μ)) :
    ‖selfAdjointRealLinearEquiv f‖ = ‖f‖ := by
  refine congrArg ENNReal.toReal
    (eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_)
  filter_upwards [Complex.ofRealCLM.coeFn_compLp' (selfAdjointRealLinearEquiv f)]
    with x hx
  simpa only [selfAdjointRealLinearEquiv_apply, compLp_ofReal_re,
    Complex.ofRealCLM_apply, Complex.norm_real] using (congrArg norm hx).symm

/-- Domination of self-adjoint absolute values implies domination of their quasi-norms. -/
private lemma norm_le_norm_selfAdjoint [Fact (0 < p)]
    {f g : selfAdjoint (Lp ℂ p μ)} (h : |f| ≤ |g|) : ‖f‖ ≤ ‖g‖ := by
  let e : VecLatEquiv (selfAdjoint (Lp ℂ p μ)) (Lp ℝ p μ) :=
    { selfAdjointRealLinearEquiv with
      map_sup' := fun _ _ ↦ selfAdjointRealLinearEquiv.apply_symm_apply _
      map_inf' := fun _ _ ↦ selfAdjointRealLinearEquiv.apply_symm_apply _ }
  exact (norm_selfAdjointRealLinearEquiv f).symm.le.trans
    ((HasSolidQuasiSeminorm.norm_le_norm_of_abs_le_abs
      (x := e f) (y := e g)
      ((e.toVecLatHom.map_abs f).symm.le.trans
        ((e.toOrderIso.monotone h).trans (e.toVecLatHom.map_abs g).le))).trans_eq
          (norm_selfAdjointRealLinearEquiv g))

/-- For `0 < p`, the self-adjoint part of `Lp ℂ p μ` is a quasi-Banach lattice. -/
noncomputable instance instQuasiBanachLatticeSelfAdjoint [Fact (0 < p)] :
    QuasiBanachLattice (selfAdjoint (Lp ℂ p μ)) := by
  let e : LinearQuasiSeminormIsometryEquiv ℝ (selfAdjoint (Lp ℂ p μ)) (Lp ℝ p μ) :=
    { selfAdjointRealLinearEquiv with norm_map' := norm_selfAdjointRealLinearEquiv }
  exact
    { toVectorLattice := inferInstance
      toCompleteSpace := e.toQuasiSeminormIsometryEquiv.quasiSeminormCompleteSpace_iff.mpr
        inferInstance
      solid := fun {_ _} h ↦ norm_le_norm_selfAdjoint h
      norm_smul := fun r x ↦ by
        simpa only [← norm_selfAdjointRealLinearEquiv, map_smul] using
          (_root_.norm_smul r (selfAdjointRealLinearEquiv x)) }

/-! ### Lattice modulus on `Lp ℂ p μ` -/

open scoped ComplexStarModule

/-- The transported real part agrees almost everywhere with the pointwise real part. -/
private lemma selfAdjointRealLinearEquiv_realPart_coeFn (f : Lp ℂ p μ) :
    selfAdjointRealLinearEquiv (ℜ f) =ᵐ[μ] fun x ↦ (f x).re := by
  rw [selfAdjointRealLinearEquiv_apply, realPart_apply_coe]
  change Complex.reCLM.compLp ((2 : ℝ)⁻¹ • (f + star f)) =ᵐ[μ] fun x ↦ (f x).re
  filter_upwards [Complex.reCLM.coeFn_compLp' ((2 : ℝ)⁻¹ • (f + star f)),
    coeFn_smul (2 : ℝ)⁻¹ (f + star f), coeFn_add f (star f), coeFn_star f]
    with x hre hsmul hadd hstar
  rw [hre, hsmul, Pi.smul_apply, hadd, Pi.add_apply, hstar]
  simp
  ring

/-- The transported imaginary part agrees almost everywhere with the pointwise imaginary part. -/
private lemma selfAdjointRealLinearEquiv_imaginaryPart_coeFn (f : Lp ℂ p μ) :
    selfAdjointRealLinearEquiv (ℑ f) =ᵐ[μ] fun x ↦ (f x).im := by
  filter_upwards [selfAdjointRealLinearEquiv_realPart_coeFn (Complex.I • f),
    coeFn_neg (selfAdjointRealLinearEquiv (ℑ f)), coeFn_smul Complex.I f]
    with x hre hneg hI
  simpa only [realPart_I_smul, map_neg, hneg, Pi.neg_apply, hI, Pi.smul_apply,
    smul_eq_mul, Complex.I_mul_re, neg_neg] using congrArg Neg.neg hre

/-- Transported rotations agree almost everywhere with pointwise real rotations. -/
private lemma selfAdjointRealLinearEquiv_rotation_coeFn (f : Lp ℂ p μ) (θ : ℝ) :
    selfAdjointRealLinearEquiv (Real.cos θ • ℜ f + Real.sin θ • ℑ f) =ᵐ[μ]
      fun x ↦ Real.cos θ * (f x).re + Real.sin θ * (f x).im := by
  rw [map_add, map_smul, map_smul]
  exact (coeFn_add _ _).trans <|
    ((coeFn_smul _ _).trans
      ((selfAdjointRealLinearEquiv_realPart_coeFn f).fun_comp (Real.cos θ • ·))).add
    ((coeFn_smul _ _).trans
      ((selfAdjointRealLinearEquiv_imaginaryPart_coeFn f).fun_comp (Real.sin θ • ·)))

/-- An upper bound for all rotations dominates the pointwise modulus almost everywhere. -/
private lemma norm_le_coeFn_of_rotations_le (f : Lp ℂ p μ)
    (u : selfAdjoint (Lp ℂ p μ))
    (hu : ∀ θ : ℝ, Real.cos θ • ℜ f + Real.sin θ • ℑ f ≤ u) :
    ∀ᵐ x ∂μ, ‖f x‖ ≤ selfAdjointRealLinearEquiv u x := by
  have hq (q : ℚ) : ∀ᵐ x ∂μ,
      Real.cos (q : ℝ) * (f x).re + Real.sin (q : ℝ) * (f x).im ≤
        selfAdjointRealLinearEquiv u x :=
    (selfAdjointRealLinearEquiv_rotation_coeFn f q).symm.trans_le
      ((coeFn_le _ _).mpr (show selfAdjointRealLinearEquiv
        (Real.cos (q : ℝ) • ℜ f + Real.sin (q : ℝ) • ℑ f) ≤
          selfAdjointRealLinearEquiv u from hu q))
  filter_upwards [ae_all_iff.mpr hq] with x hx
  exact (Complex.norm_le_iff_rat_rotations_le (f x) _).mpr hx

/-- The pointwise modulus represents the least upper bound of all rotations in `Lp`. -/
private lemma normLp_isLUB_rotations (f : Lp ℂ p μ) :
    IsLUB (VectorLattice.rotationRange (ℜ f) (ℑ f))
      (selfAdjointRealLinearEquiv.symm
        ((Lp.memLp f).norm.toLp (fun x ↦ ‖f x‖))) := by
  constructor
  · rintro _ ⟨θ, rfl⟩
    refine (show selfAdjointRealLinearEquiv (Real.cos θ • ℜ f + Real.sin θ • ℑ f) ≤
        selfAdjointRealLinearEquiv (selfAdjointRealLinearEquiv.symm
          ((Lp.memLp f).norm.toLp (fun x ↦ ‖f x‖))) from
      ((coeFn_le _ _).mp ?_).trans_eq (selfAdjointRealLinearEquiv.apply_symm_apply _).symm)
    filter_upwards [selfAdjointRealLinearEquiv_rotation_coeFn f θ,
      (Lp.memLp f).norm.coeFn_toLp] with x hrot hnorm
    exact (hrot.trans_le ((Complex.norm_isLUB_rotations (f x)).1 ⟨θ, rfl⟩)).trans_eq
      hnorm.symm
  · intro u hu
    exact (show selfAdjointRealLinearEquiv
        (selfAdjointRealLinearEquiv.symm ((Lp.memLp f).norm.toLp (fun x ↦ ‖f x‖))) ≤
          selfAdjointRealLinearEquiv u from
      (selfAdjointRealLinearEquiv.apply_symm_apply _).le.trans
        ((coeFn_le _ _).mp ((Lp.memLp f).norm.coeFn_toLp.trans_le
          (norm_le_coeFn_of_rotations_le f u (fun θ ↦ hu ⟨θ, rfl⟩)))))

/-- The lattice modulus on `Lp ℂ p μ` agrees almost everywhere with the pointwise modulus. -/
theorem modulus_coeFn [Fact (0 < p)] (f : Lp ℂ p μ) :
    (|f|_ℂ : Lp ℂ p μ) =ᵐ[μ] fun x ↦ (‖f x‖ : ℂ) := by
  rw [ComplexVectorLattice.modulus_eq_of_isLUB (normLp_isLUB_rotations f),
    selfAdjointRealLinearEquiv_symm_apply_coe]
  exact (Complex.ofRealCLM.coeFn_compLp' _).trans
    ((Lp.memLp f).norm.coeFn_toLp.fun_comp Complex.ofReal)

/-- The lattice modulus preserves the `Lp` quasi-norm. -/
private lemma norm_modulus [Fact (0 < p)] (f : Lp ℂ p μ) : ‖|f|_ℂ‖ = ‖f‖ := by
  refine congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
    (Lp.aestronglyMeasurable (|f|_ℂ : Lp ℂ p μ)) (Lp.aestronglyMeasurable f) ?_)
  exact (modulus_coeFn f).mono fun x hx ↦
    (congrArg norm hx).trans ((Complex.norm_real _).trans (norm_norm (f x)))

/-- For `0 < p`, `Lp ℂ p μ` is a complex quasi-Banach lattice. -/
noncomputable instance instComplexQuasiBanachLattice [Fact (0 < p)] :
    ComplexQuasiBanachLattice (Lp ℂ p μ) := by
  exact { norm_modulus := norm_modulus }

/-! ### Complex Banach lattice structure -/

/-- For `1 ≤ p`, the self-adjoint part of `Lp ℂ p μ` is a Banach lattice. -/
noncomputable instance instBanachLatticeSelfAdjoint [Fact (1 ≤ p)] :
    BanachLattice (selfAdjoint (Lp ℂ p μ)) := by
  letI : Fact (0 < p) := ⟨lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)⟩
  let e : selfAdjoint (Lp ℂ p μ) ≃ₗᵢ[ℝ] Lp ℝ p μ :=
    { selfAdjointRealLinearEquiv with norm_map' := norm_selfAdjointRealLinearEquiv }
  exact
    { solid := fun {_ _} h ↦ norm_le_norm_selfAdjoint h
      norm_smul := _root_.norm_smul
      toCompleteSpace := (completeSpace_congr (e := e.toEquiv)
        e.isometry.isUniformEmbedding).mpr inferInstance }

/-- For `1 ≤ p`, `Lp ℂ p μ` is a complex Banach lattice. -/
noncomputable instance instComplexBanachLattice [Fact (1 ≤ p)] :
    ComplexBanachLattice (Lp ℂ p μ) := by
  letI : Fact (0 < p) := ⟨lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)⟩
  exact { norm_modulus := norm_modulus }

end MeasureTheory.Lp
