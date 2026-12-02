module
public import Aeneas.Std.Scalar.Core
public import Aeneas.Std.Scalar.Elab
public section

namespace Aeneas.Std

open Result Error ScalarElab

/-!
# Wrapping Neg

Wrapping (modular) negation. Computes `-x`, wrapping around at the boundary of the type.
-/

@[expose] def UScalar.wrapping_neg {ty} (x : UScalar ty) : UScalar ty := ⟨ -x.bv ⟩

@[expose] def IScalar.wrapping_neg {ty} (x : IScalar ty) : IScalar ty := ⟨ -x.bv ⟩

uscalar @[expose, step_pure_def]
def «%S».wrapping_neg : «%S» → «%S» := @UScalar.wrapping_neg UScalarTy.«%S»

iscalar @[expose, step_pure_def]
def «%S».wrapping_neg : «%S» → «%S» := @IScalar.wrapping_neg IScalarTy.«%S»

/- [core::num::{_}::wrapping_neg] -/
uscalar @[expose, step_pure_def]
def core.num.«%S».wrapping_neg : «%S» → «%S» := @UScalar.wrapping_neg UScalarTy.«%S»

/- [core::num::{_}::wrapping_neg] -/
iscalar @[expose, step_pure_def]
def core.num.«%S».wrapping_neg : «%S» → «%S» := @IScalar.wrapping_neg IScalarTy.«%S»

@[simp, bvify] theorem UScalar.wrapping_neg_bv_eq {ty} (x : UScalar ty) :
  (wrapping_neg x).bv = -x.bv := by
  simp only [wrapping_neg]

uscalar @[simp, bvify, grind =, agrind =] theorem «%S».wrapping_neg_bv_eq (x : «%S») :
  («%S».wrapping_neg x).bv = -x.bv := by
  simp [«%S».wrapping_neg]

uscalar @[simp, bvify, grind =, agrind =] theorem core.num.«%S».wrapping_neg_bv_eq (x : «%S») :
  (core.num.«%S».wrapping_neg x).bv = -x.bv := by
  simp [core.num.«%S».wrapping_neg]

@[simp, bvify] theorem IScalar.wrapping_neg_bv_eq {ty} (x : IScalar ty) :
  (wrapping_neg x).bv = -x.bv := by
  simp only [wrapping_neg]

iscalar @[simp, bvify, grind =, agrind =] theorem «%S».wrapping_neg_bv_eq (x : «%S») :
  («%S».wrapping_neg x).bv = -x.bv := by
  simp [«%S».wrapping_neg]

iscalar @[simp, bvify, grind =, agrind =] theorem core.num.«%S».wrapping_neg_bv_eq (x : «%S») :
  (core.num.«%S».wrapping_neg x).bv = -x.bv := by
  simp [core.num.«%S».wrapping_neg]

@[simp] theorem UScalar.wrapping_neg_val_eq {ty} (x : UScalar ty) :
  (wrapping_neg x).val = (UScalar.size ty - x.val) % UScalar.size ty := by
  simp only [wrapping_neg, val, UScalar.size_def]
  simp only [BitVec.toNat_neg, bv_toNat]

uscalar @[simp, grind =, agrind =] theorem «%S».wrapping_neg_val_eq (x : «%S») :
  («%S».wrapping_neg x).val = (UScalar.size .«%S» - x.val) % UScalar.size .«%S» :=
  UScalar.wrapping_neg_val_eq x

uscalar @[simp, grind =, agrind =] theorem core.num.«%S».wrapping_neg_val_eq (x : «%S») :
  (core.num.«%S».wrapping_neg x).val = (UScalar.size .«%S» - x.val) % UScalar.size .«%S» :=
  UScalar.wrapping_neg_val_eq x

@[simp] theorem IScalar.wrapping_neg_val_eq {ty} (x : IScalar ty) :
  (wrapping_neg x).val = Int.bmod (-x.val) (2 ^ ty.numBits) := by
  simp only [wrapping_neg, val]
  simp only [BitVec.toInt_neg, bv_toInt_eq]

iscalar @[simp, grind =, agrind =] theorem «%S».wrapping_neg_val_eq (x : «%S») :
  («%S».wrapping_neg x).val = Int.bmod (-x.val) (2 ^ %BitWidth) :=
  IScalar.wrapping_neg_val_eq x

iscalar @[simp, grind =, agrind =] theorem core.num.«%S».wrapping_neg_val_eq (x : «%S») :
  (core.num.«%S».wrapping_neg x).val = Int.bmod (-x.val) (2 ^ %BitWidth) :=
  IScalar.wrapping_neg_val_eq x

end Aeneas.Std
