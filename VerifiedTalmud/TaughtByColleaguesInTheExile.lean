import VerifiedTalmud.Catalog
/-! 6b:15. Rav Asi, who came up from Babylonia to Rabbi Yoḥanan, is the Amora of the Land of Israel catalogued as rabbi-assi (its aliases include Rav Asi); this identification is assumed. His colleagues in the exile, the Sages of Babylonia, had already taught him. The first flag is that the teachers were his colleagues; the second that they were in the exile. -/
namespace Talmud.TaughtByColleaguesInTheExile
open Catalog

def words : List String := ["א\"ל", "רב", "אסי", "לרבי", "יוחנן", "כבר", "לימדוני", "חבירי", "שבגולה"]

abbrev speaker : Person := «rabbi-assi»
abbrev listener : Person := «rabbi-yochanan-b-napacha»
abbrev alreadyTaught (colleagues inExile : Bool) : Bool := colleagues && inExile

def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 1).take 2 = ["רב", "אסי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 2 = ["לרבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 1).take 4 = ["רב", "אסי", "לרבי", "יוחנן"]) ∧
    (speaker = «rabbi-assi» ∧ listener = «rabbi-yochanan-b-napacha») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 4 = ["כבר", "לימדוני", "חבירי", "שבגולה"]) ∧
    (alreadyTaught true true = true ∧ alreadyTaught c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TaughtByColleaguesInTheExile
