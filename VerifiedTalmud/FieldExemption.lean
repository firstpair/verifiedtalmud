import VerifiedTalmud.Catalog

/-!
SOURCE: Rosh Hashanah 35a:12. The revised report of Rabban Gamliel's scope after the objection at 35a:10 and Abba's analogy at 35a:11.
MODEL: Compare the two absent groups, with unavoidable work assigned to the fields. Keep priestly blessing distinct from prayer.
-/
namespace Talmud.FieldExemption
open Catalog

def covered (report : Person) (absentInField : Prop) :=
  report = «rabban-gamliel» ∧ absentInField

def analogy (report : Person) (behind : Prop) :=
  report = «abba-b-rav-binyamin-b-hiyya» ∧ ¬ behind

theorem reversal :
    ¬ (covered «rabban-gamliel» True → covered «rabban-gamliel» False) := by
  simp [covered]

theorem matchCases (field behind : Prop) :
    (covered «rabban-gamliel» field ↔ analogy «abba-b-rav-binyamin-b-hiyya» behind)
      ↔ (field ↔ ¬ behind) := by
  simp [covered,analogy]

theorem noWeakening (city : Prop)
    (h : (covered «rabban-gamliel» False ∨ city) →
      analogy «abba-b-rav-binyamin-b-hiyya» True) : ¬ city := by
  simp [covered,analogy] at h
  exact h

end Talmud.FieldExemption
