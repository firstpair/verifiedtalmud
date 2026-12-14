import VerifiedTalmud.Catalog
/-! 174b:9. Moshe bar Atzrei guaranteed his daughter-in-law’s marriage contract. His son Rav Huna is not linked to a catalog entry. Let k be the marriage contract collected from the father and h the household’s means before. Divorce, collection and remarriage leave them with both. -/
namespace Talmud.GuarantorFatherInLaw
open Catalog

def words : List String := ["וכן", "היה", "רשב\"ג", "אומר", "הערב", "לאשה", "בכתובתה", "[וכו']:", "משה", "בר", "עצרי", "ערבא", "דכתובתה", "דכלתיה", "הוה", "רב", "הונא", "בריה", "צורבא", "מדרבנן", "הוה", "ודחיקא", "ליה", "מילתא", "אמר", "אביי", "ליכא", "דניזיל", "דנסביה", "עצה", "לרב", "הונא", "דנגרשה", "לדביתהו", "ותיזיל", "ותגבי", "כתובה", "מאבוה", "והדר", "נהדרה"]

abbrev guarantorOfKetuba : Person := «moshe-b-atzrei»

def inPassage (p : Person) : Bool :=
  if p = «moshe-b-atzrei» then decide ((words.drop 8).take 3 = ["משה", "בר", "עצרי"]) else
  if p = «abaye» then decide ((words.drop 24).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase  :
    (inPassage «moshe-b-atzrei» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 8).take 7 = ["משה", "בר", "עצרי", "ערבא", "דכתובתה", "דכלתיה", "הוה"]) ∧
    (guarantorOfKetuba = «moshe-b-atzrei») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h k after : Nat) :
    (inPassage «moshe-b-atzrei» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 34).take 6 = ["ותיזיל", "ותגבי", "כתובה", "מאבוה", "והדר", "נהדרה"]) ∧
    (h + k = after → 0 < k → h < after) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.GuarantorFatherInLaw
