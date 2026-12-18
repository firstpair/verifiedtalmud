import VerifiedTalmud.Catalog
/-! 63a:15. The flag says whether he adds the case of “I do not want it”. That she may refuse with “I do not want it”. -/
namespace Talmud.RabbiAndTheFirstTanna
open Catalog

def words : List String := ["רבי", "היינו", "ת\"ק", "איבעית", "אימא", "אי", "איפשי", "אתא", "לאשמועי'", "ואיבעית", "אימא", "הא", "קא", "משמע", "לן", "מאן", "ת\"ק", "רבי"]

abbrev differs2403 (iDoNotWant : Bool) : Bool := iDoNotWant

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 2 = ["רבי", "היינו"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 0).take 3 = ["רבי", "היינו", "ת\"ק"]) ∧
    (differs2403 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     (words.drop 5).take 4 = ["אי", "איפשי", "אתא", "לאשמועי'"]) ∧
    (differs2403 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbiAndTheFirstTanna
