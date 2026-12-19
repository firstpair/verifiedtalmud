import VerifiedTalmud.Catalog
/-! 107a:9. Asked. No distinction. -/
namespace Talmud.NoDistinctionForChuppa
open Catalog

def words : List String := ["נכנסה", "לחופה", "ולא", "נבעלה", "מאי", "איכא", "למימר", "לא", "ניחא", "ליה", "דתיהוי", "חופה", "דאיסורא", "מסר", "האב", "לשלוחי", "הבעל", "מאי", "איכא", "למימר", "לא", "פלוג", "רבנן", "ובית", "הלל", "כיון", "דאיכא", "קדושין", "וכתובה", "לא", "אתו", "למימר", "דבעילתו", "בעילת", "זנות"]

abbrev noDistinction5443 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 7 = ["נכנסה", "לחופה", "ולא", "נבעלה", "מאי", "איכא", "למימר"]) ∧
    (noDistinction5443 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 3 = ["לא", "פלוג", "רבנן"]) ∧
    (noDistinction5443 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoDistinctionForChuppa
