import VerifiedTalmud.Catalog
/-! 11b:19. The first flag says the owner excluded the fetus from the consecration, the second that we follow the view that offspring of sacrificial animals are sanctified only at birth. Either one leaves the unborn fetus non-sacred. The first flag says the fetus was excluded, the second that the mother was slaughtered inside the courtyard. Abaye asks whether that is slaughtering non-sacred animals in the courtyard only when the fetus is non-sacred and the slaughter took place inside; the question is not resolved here. -/
namespace Talmud.ExcludedFetusSlaughteredInside
open Catalog

def words : List String := ["בעא", "מיניה", "אביי", "מרב", "יוסף", "היא", "שלמי'", "וולדה", "חולין", "ושחטה", "בפנים", "מהו", "למ\"ד", "ולדי", "קדשים", "בהוייתן", "הן", "קדושין", "מי", "הוי", "חולין", "בעזרה", "או", "לא"]

abbrev fetusSacred (excluded sanctifiedAtBirth : Bool) : Bool := !excluded && !sanctifiedAtBirth
abbrev dilemma (excluded inside : Bool) : Bool := !fetusSacred excluded false && inside

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 3 = ["בעא", "מיניה", "אביי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 3).take 2 = ["מרב", "יוסף"]) else
  false

theorem textualCase (e b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 7).take 3 = ["וולדה", "חולין", "ושחטה"]) ∧
    (fetusSacred e b = false ↔ e = true ∨ b = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases b <;> decide

theorem consequence (e i : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 9).take 3 = ["ושחטה", "בפנים", "מהו"]) ∧
    (dilemma e i = true ↔ e = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases i <;> decide

end Talmud.ExcludedFetusSlaughteredInside
