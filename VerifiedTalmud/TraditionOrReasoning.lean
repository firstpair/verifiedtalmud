import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 60a:17. A true flag marks a received tradition, a false flag reasoning. Rav Yosef’s reply declines to choose. -/
namespace Talmud.TraditionOrReasoning
open Catalog

def words : List String := ["אמר", "ליה", "אביי", "לרב", "יוסף", "הא", "דרבי", "יצחק", "גמרא", "או", "סברא", "אמר", "ליה", "מאי", "נפקא", "לן", "מינה", "אמר", "ליה", "גמרא", "גמור", "זמורתא", "תהא:"]

abbrev tradition (received : Bool) := received

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["אביי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 4).take 1 = ["יוסף"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 6).take 2 = ["דרבי", "יצחק"]) else
  false

theorem textualCase (a b : Bool) :
    (participant «rabbi-yitzhak» = true) ∧
    ((inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 8).take 3 = ["גמרא", "או", "סברא"]) ∧
    (tradition a ≠ tradition b ↔ a ≠ b)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (t : Bool) :
    (participant «rabbi-yitzhak» = true) ∧
    ((inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 19).take 4 = ["גמרא", "גמור", "זמורתא", "תהא:"]) ∧
    (tradition t = true ↔ t = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TraditionOrReasoning
