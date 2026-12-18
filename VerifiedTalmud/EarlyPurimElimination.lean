import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Taanit 18b:1-4. Rava’s mutual exclusion of the two Purim dates combines with the two intervening commemorations in the proposed early reading.
MODEL: Model only the initial elimination among days eleven through fifteen before further discussion. Let n and t activate the Nicanor and Trajan objections.
-/
namespace Talmud.EarlyPurimElimination
open Catalog

def test (v : Person) (n t : Prop) (d : Nat) := v=«rava» ∧ (11≤d ∧ d≤15 ∧ d≠14 ∧ d≠15 ∧ (n → d≠13) ∧ (t → d≠12))

def attribution3 : List String := ["ואלא", "בני", "ארביסר", "וקא", "קרי", "ליה", "בתליסר", "יום", "ניקנור", "הוא", "ואלא", "בני", "ארביסר", "וקא", "קרי", "ליה", "בתריסר", "יום", "טוריינוס", "הוא"]

def participant (p : Person) : Bool :=
  if p = «nicanor-greek-general» then decide ((attribution3.drop 8).take 1 = ["ניקנור"]) else
  if p = «trajanus» then decide ((attribution3.drop 18).take 1 = ["טוריינוס"]) else
  false

theorem criterion (d : Nat) :
    (participant «nicanor-greek-general» = true ∧
     participant «trajanus» = true) ∧
    (test «rava» True True d ↔ d=11) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (n t : Prop) :
    (participant «nicanor-greek-general» = true ∧
     participant «trajanus» = true) ∧
    ((test «rava» n t 12 ∨ test «rava» n t 13) ↔ ¬(n ∧ t)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.EarlyPurimElimination
