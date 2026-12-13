import VerifiedTalmud.Catalog

namespace Talmud.VowLanguage
open Catalog
set_option autoImplicit false

/-! Nedarim 77b:4,6–9 and 78a:1. Separate censure for making
a vow from the subsequent means of release. -/

/-- Proposed readings about the sin in view here. The first clause
is Deut 23:23 as quoted. The last is Zevid's *additional* inference. -/
def teaching (p : Person) (vowed : Prop) (fault : Bool → Prop) :=
  (p = «rav-dimi-brother-of-rav-safra» ∧ (vowed → fault false) ∧
    (vowed → fault true)) ∨
  (p = «rav-zevid» ∧ ∀ kept, (¬ vowed → ¬ fault kept) ∧ (vowed → fault kept))

theorem verse_alone :
    ∃ (v : Prop) (f : Bool → Prop), (∀ kept, ¬ v → ¬ f kept) ∧ v ∧
      ¬ teaching «rav-dimi-brother-of-rav-safra» v f := by
  exact ⟨True,fun _ => False,by simp [teaching,«rav-dimi-brother-of-rav-safra»,«rav-zevid»]⟩

theorem reading_equivalence (v : Prop) (f : Bool → Prop) (verse : ∀ kept, ¬ v → ¬ f kept) :
    teaching «rav-zevid» v f ↔
    teaching «rav-dimi-brother-of-rav-safra» v f := by
  simp [teaching,«rav-zevid»,«rav-dimi-brother-of-rav-safra»,Bool.forall_bool]
  grind

inductive Capacity where | husband | sage
inductive Words where | nullify | dissolve

def authorized : Capacity → Words → Prop
  | .husband, .nullify | .sage, .dissolve => True
  | _, _ => False

theorem cannot_rank_powers :
    ¬ (∀ w, authorized .husband w → authorized .sage w) ∧
    ¬ (∀ w, authorized .sage w → authorized .husband w) := by
  exact ⟨fun h => h .nullify trivial, fun h => h .dissolve trivial⟩

theorem matching_unique (c d : Capacity) (w : Words)
    (a : authorized c w) (b : authorized d w) : c = d := by
  cases c <;> cases d <;> cases w <;> simp [authorized] at *

inductive School where | shammai | hillel
  deriving DecidableEq

/-- Test only the need for an additional explicit formula where
the husband has inwardly canceled and given the food invitation. -/
def sufficient (s : School) (sabbath spoken : Prop) :=
  s = .hillel ∨ sabbath ∨ spoken

theorem speech_matters (day said : Prop) :
    (¬ (sufficient .shammai day said ↔ sufficient .hillel day said)) ↔
       ¬ day ∧ ¬ said := by
  simp [sufficient]

theorem invitation_not_proof :
    ¬ ∃ test : Prop → Prop, ∀ invited inward : Prop,
      test invited ↔ invited ∧ inward := by
  rintro ⟨test,h⟩
  exact (h True False).mp ((h True True).mpr ⟨trivial,trivial⟩) |>.2

end Talmud.VowLanguage
