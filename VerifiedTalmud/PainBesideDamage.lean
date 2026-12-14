import VerifiedTalmud.Catalog
/-! 84a:11–12. Rav Zevid cites the reading in the name of Rabba, who is not linked here. The objection says the difference between the two pains could be paid. -/
namespace Talmud.PainBesideDamage
open Catalog

def paragraph11 : List String := ["רב", "זביד", "משמיה", "דרבה", "אמר", "אמר", "קרא", "(שמות", "כא,", "כה)", "פצע", "תחת", "פצע", "ליתן", "צער", "במקום", "נזק", "ואי", "סלקא", "דעתך", "ממש", "כי", "היכי", "דלהאי", "הוי", "ליה", "צערא", "להאי", "נמי", "אית", "ליה", "צערא"]
def paragraph12 : List String := ["ומאי", "קושיא", "דלמא", "איכא", "איניש", "דמפנק", "אית", "ליה", "צערא", "טפי", "ואיכא", "איניש", "דלא", "מפנק", "לית", "ליה", "צערא", "למאי", "נפקא", "מינה", "למתבי", "ליה", "היאך", "דביני", "ביני"]

def words : List String := paragraph11 ++ paragraph12
abbrev payments (damage pain : Bool) : Nat := (if damage then 1 else 0) + (if pain then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((words.drop 1).take 1 = ["זביד"]) else
  false

theorem textualCase  :
    (inPassage «rav-zevid» = true ∧
     (words.drop 10).take 7 = ["פצע", "תחת", "פצע", "ליתן", "צער", "במקום", "נזק"]) ∧
    (payments true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (delicate tough extra : Nat) :
    (inPassage «rav-zevid» = true ∧
     (words.drop 37).take 5 = ["דמפנק", "אית", "ליה", "צערא", "טפי"]) ∧
    (delicate = tough + extra → 0 < extra → tough < delicate ∧ delicate - tough = extra) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.PainBesideDamage
