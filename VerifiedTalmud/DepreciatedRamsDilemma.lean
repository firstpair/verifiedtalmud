import VerifiedTalmud.Catalog
/-! 27a:22. Rabbi Elazar’s question contrasts quality with a two-sela minimum. The quality reading accepts the best available animal at any price. Using whole sela as the price unit, a price below two separates the alternatives. The dilemma is left open. -/
namespace Talmud.DepreciatedRamsDilemma
open Catalog

def words : List String := ["בעי", "ר\"א", "הוזלו", "טלאים", "בעולם", "מהו", "מי", "אמרינן", "(דברים", "יב,", "יא)", "מבחר", "נדריכם", "בעינן", "והא", "איכא", "או", "דילמא", "(ויקרא", "ה,", "טו)", "כסף", "שקלים", "בעינן", "וליכא"]

def qualifies (priceRule bestAvailable : Bool) (sela : Nat) : Bool :=
  if priceRule then decide (2 ≤ sela) else bestAvailable

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 0).take 2 = ["בעי", "ר\"א"]) else
  false

theorem textualCase (price : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 2).take 4 = ["הוזלו", "טלאים", "בעולם", "מהו"] ∧
     (words.drop 11).take 5 = ["מבחר", "נדריכם", "בעינן", "והא", "איכא"]) ∧
    (qualifies false true price = true) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (p : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 21).take 4 = ["כסף", "שקלים", "בעינן", "וליכא"]) ∧
    (qualifies false true p ≠ qualifies true true p ↔ p < 2) := by
  refine ⟨by decide, ?_⟩
  simp [qualifies]

end Talmud.DepreciatedRamsDilemma
