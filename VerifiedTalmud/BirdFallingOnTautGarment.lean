import VerifiedTalmud.Catalog
/-! 51b:14–16. The first flag marks a hard surface, the second a garment stretched taut. A taut garment raises the concern; a slack one does not. The first flag marks a hard surface, the second a taut one. Palm fibres (nevara) are hard and raise the concern; strips of palm bark (timḥata) are soft and do not. -/
namespace Talmud.BirdFallingOnTautGarment
open Catalog

def paragraph14 : List String := ["גלימא", "מתיח", "חיישינן", "דלא", "מתיח", "לא", "חיישינן", "עוף", "ומעופף", "לא", "חיישינן", "איזלא", "ומקרבי", "קיטרי", "חיישינן", "לא", "מקרבי", "קיטרי", "לא", "חיישינן"]
def paragraph15 : List String := ["כיתנא", "דעביד", "בטוני", "חיישינן", "דהאי", "גיסא", "ודהאי", "גיסא", "לא", "חיישינן", "אסורייתא", "חיישינן", "כיתנא", "דדייק", "ונפיץ", "לא", "חיישינן", "דייק", "ולא", "נפיץ", "חיישינן", "דעביד", "ביזרי", "כיון", "דאיכא", "ביה", "קטרי", "חיישינן", "דקתא", "חיישינן", "דקדקתא", "לא", "חיישינן"]
def paragraph16 : List String := ["נברא", "חיישינן", "תימחתא", "לא", "חיישינן", "קיטמא", "נהילא", "חיישינן", "לא", "נהילא", "לא", "חיישינן"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev concern (hard taut : Bool) := hard || taut

theorem textualCase (h : Bool) :
    ((words.drop 0).take 3 = ["גלימא", "מתיח", "חיישינן"]) ∧
    (concern h true = true ∧ concern false false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (t : Bool) :
    ((words.drop 53).take 5 = ["נברא", "חיישינן", "תימחתא", "לא", "חיישינן"]) ∧
    (concern true t = true ∧ concern false false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.BirdFallingOnTautGarment
