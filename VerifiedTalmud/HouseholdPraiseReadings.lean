import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 17a:15-16. Two explanations of praise for the royal household distinguish daytime examination and an exceptional reason for a daytime practice.
MODEL: Test whether the praise can be explained by the proposed examination reading or by the concern about sleep in the reply, without deciding textual priority.
-/
namespace Talmud.HouseholdPraiseReadings
open Catalog

def test (e s : Prop) := e ∨ s

def attribution15 : List String := ["תא", "שמע", "ושל", "בית", "מונבז", "המלך", "היו", "עושין", "ג'", "דברים", "ומזכירין", "אותן", "לשבח", "היו", "משמשין", "מטותיהם", "ביום", "ובודקין", "מטותיהם", "במילא", "פרהבא", "ונוהגין", "טומאה", "וטהרה", "בשלגים", "קתני", "מיהא", "משמשין", "מטותיהן", "ביום"]

def participant (p : Person) : Bool :=
  if p = «munbaz» then decide ((attribution15.drop 4).take 2 = ["מונבז", "המלך"]) else
  false

theorem criterion (e s : Prop) :
    (participant «munbaz» = true) ∧
    (test e s ∧ ¬test False s ↔ e ∧ ¬s) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (e s : Prop) :
    (participant «munbaz» = true) ∧
    (test e s ∧ test (¬e) s ↔ s) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.HouseholdPraiseReadings
