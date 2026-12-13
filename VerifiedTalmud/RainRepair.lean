import VerifiedTalmud.Catalog


namespace Talmud.RainRepair
open Catalog
set_option autoImplicit false

/-! Rainy-season restoration at the later blessing. The two
omissions are tracked independently, with no other defects. -/
inductive Need where | request | mention
def source : Need → Option Person
  | .request => some «rav-huna»
  | .mention => none

def complete (asked rain dew askLater sayLater : Prop) :=
  (asked ∨ askLater) ∧ (rain ∨ dew ∨ sayLater)

theorem repeat_test (a r d x y : Prop) :
    ¬complete a r d x y ↔ (¬a ∧ ¬x) ∨ (¬r ∧ ¬d ∧ ¬y) := by
  unfold complete
  grind

theorem dew_limit (a x : Prop) :
    complete a False True x False ↔ a ∨ x := by
  simp [complete]

/-- The second case is the extension by analogy. -/
def repaired (n : Need) (dew askLater sayLater : Prop) :=
  match n with
  | .request => askLater
  | .mention => dew ∨ sayLater

theorem separate (n : Need) (d x y : Prop) (a : x) (h : ¬d) (b : ¬y) :
    repaired n d x y ↔ source n = some «rav-huna» := by
  cases n <;> simp [repaired,source,a,h,b] <;> decide

theorem no_exchange (x y : Prop) :
    complete False False False x y ↔ x ∧ y := by
  simp [complete]

theorem indistinguishable :
    ¬ ∃ f : Prop → Prop, ∀ x y : Prop,
      f (x ∨ y) ↔ complete False False False x y := by
  rintro ⟨f,h⟩
  have a := h True True
  have b := h True False
  simp [complete] at a b
  contradiction

inductive Scope where | broad | qualified
def sourceOf : Scope → Option Person
  | .broad => none
  | .qualified => some «rebbi-abba-mari-the-brother-of-rebbi-yose»
def returnRule (s : Scope) (fixed : Prop) :=
  s = .broad ∨ ¬ fixed

theorem qualification (s : Scope) (x : Prop) :
    (returnRule .broad x ∧ ¬returnRule s x) ↔
    sourceOf s = some «rebbi-abba-mari-the-brother-of-rebbi-yose» ∧ x := by
  cases s <;> simp [returnRule,sourceOf]

end Talmud.RainRepair
