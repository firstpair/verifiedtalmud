import VerifiedTalmud.Catalog
/-! 12a:16. The first flag marks the view that living animals can be rejected, the second that the animal was once unfit. Only together do they reject it permanently. Rejection follows only on that view and only after unfitness. -/
namespace Talmud.LivingAnimalsRejected
open Catalog

def words : List String := ["א\"ל", "רבי", "זירא", "לרבי", "אבהו", "לימא", "קסבר", "רבי", "יוחנן", "בעלי", "חיים", "נדחין"]

abbrev permanentlyRejected (livingRejectable onceUnfit : Bool) : Bool := livingRejectable && onceUnfit

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 1).take 3 = ["רבי", "זירא", "לרבי"]) else
  if p = «rabbi-abahu» then decide ((words.drop 3).take 2 = ["לרבי", "אבהו"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 3 = ["קסבר", "רבי", "יוחנן"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 3 = ["בעלי", "חיים", "נדחין"]) ∧
    (permanentlyRejected true true = true ∧ permanentlyRejected false u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (l u : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 4 = ["לימא", "קסבר", "רבי", "יוחנן"]) ∧
    (permanentlyRejected l u = true ↔ l = true ∧ u = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases u <;> decide

end Talmud.LivingAnimalsRejected
