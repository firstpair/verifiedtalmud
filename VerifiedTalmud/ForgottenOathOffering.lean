import VerifiedTalmud.Catalog
/-! 26a:24–25. The first flag records forgetting the oath, the second forgetting the object. Abaye ties the offering to the first. The same record is applied when the oath was forgotten, whatever is said of the object. -/
namespace Talmud.ForgottenOathOffering
open Catalog

def paragraph24 : List String := ["אמר", "ליה", "אביי", "כלום", "מחייבת", "ליה", "קרבן", "אלא", "אמאי", "דתפיס", "בידיה", "העלם", "שבועה", "הוא"]
def paragraph25 : List String := ["לישנא", "אחרינא", "אמר", "ליה", "אביי", "לרב", "יוסף", "סוף", "סוף", "קרבן", "דקא", "מייתי", "עלה", "דהאי", "פת", "מיהת", "העלם", "שבועה", "הוא"]

def words : List String := paragraph24 ++ paragraph25
abbrev offering (forgotOath forgotObject : Bool) := forgotOath

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 4 = ["אמר", "ליה", "אביי", "כלום"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 19).take 2 = ["לרב", "יוסף"]) else
  false

theorem textualCase (o b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 3).take 8 = ["כלום", "מחייבת", "ליה", "קרבן", "אלא", "אמאי", "דתפיס", "בידיה"]) ∧
    (offering o b = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 21).take 12 = ["סוף", "סוף", "קרבן", "דקא", "מייתי", "עלה", "דהאי", "פת", "מיהת", "העלם", "שבועה", "הוא"]) ∧
    (offering true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.ForgottenOathOffering
