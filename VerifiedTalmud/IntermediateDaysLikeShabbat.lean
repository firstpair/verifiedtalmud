import VerifiedTalmud.Catalog
/-! 12a:19. Days: 0 Shabbat, 1 the intermediate days, 2 an ordinary weekday. For this rule the intermediate days are treated as Shabbat, a weekday is not. Abaye; anyone the model marks as reporting it is he. -/
namespace Talmud.IntermediateDaysLikeShabbat
open Catalog

def words : List String := ["אמר", "אביי", "נקטינן", "הלכות", "מועד", "כהלכות", "שבת"]

abbrev modelDay (day : Nat) : Nat := if day = 1 then 0 else day
abbrev tradition (p : Person) : Bool := decide (p = «abaye»)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 2).take 5 = ["נקטינן", "הלכות", "מועד", "כהלכות", "שבת"]) ∧
    (modelDay 1 = modelDay 0 ∧ modelDay 2 ≠ modelDay 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 3 = ["אמר", "אביי", "נקטינן"]) ∧
    (∀ p : Person, tradition p = true → p = «abaye») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.IntermediateDaysLikeShabbat
