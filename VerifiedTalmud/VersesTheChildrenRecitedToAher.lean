import VerifiedTalmud.Catalog
/-! 15a:13. “There is no peace, said the Lord, for the wicked.” Aḥer and Rabbi Meir are not named in this paragraph. The first flag marks the wicked, the second the righteous. “Though you wash with niter … your iniquity is marked before Me”: washing does not clean what is marked. -/
namespace Talmud.VersesTheChildrenRecitedToAher
open Catalog

def words : List String := ["תקפיה", "עייליה", "לבי", "מדרשא", "א\"ל", "לינוקא", "פסוק", "לי", "פסוקך", "אמר", "לו", "(ישעיהו", "מח,", "כב)", "אין", "שלום", "אמר", "ה'", "לרשעים", "עייליה", "לבי", "כנישתא", "אחריתי", "א\"ל", "לינוקא", "פסוק", "לי", "פסוקך", "אמר", "לו", "(ירמיהו", "ב,", "כב)", "כי", "אם", "תכבסי", "בנתר", "ותרבי", "לך", "בורית", "נכתם", "עונך", "לפני", "עייליה", "לבי", "כנישתא", "אחריתי", "א\"ל"]

abbrev peace (wicked righteous : Bool) : Bool := righteous && !wicked
abbrev clean (washed marked : Bool) : Bool := washed && !marked

theorem textualCase (r : Bool) :
    ((words.drop 14).take 2 = ["אין", "שלום"]) ∧
    (peace true r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    ((words.drop 40).take 3 = ["נכתם", "עונך", "לפני"]) ∧
    (clean true true = false ∧ clean true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VersesTheChildrenRecitedToAher
