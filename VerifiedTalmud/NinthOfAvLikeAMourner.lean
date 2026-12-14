import VerifiedTalmud.Catalog
/-! 30a:10–11. The list is taken as written: eating, drinking, anointing, wearing shoes and marital relations. One may read where he is not accustomed to read, and the sorrowful books. Only familiar reading that is not sorrowful is forbidden. -/
namespace Talmud.NinthOfAvLikeAMourner
open Catalog

def paragraph10 : List String := ["ת\"ר", "כל", "מצות", "הנוהגות", "באבל", "נוהגות", "בט'", "באב", "אסור", "באכילה", "ובשתיה", "ובסיכה", "ובנעילת", "הסנדל", "ובתשמיש", "המטה", "ואסור", "לקרות", "בתורה", "בנביאים", "ובכתובים", "ולשנות", "במשנה", "בתלמוד", "ובמדרש", "ובהלכות", "ובאגדות"]
def paragraph11 : List String := ["אבל", "קורא", "הוא", "במקום", "שאינו", "רגיל", "לקרות", "ושונה", "במקום", "שאינו", "רגיל", "לשנות", "וקורא", "בקינות", "באיוב", "ובדברים", "הרעים", "שבירמיה", "ותינוקות", "של", "בית", "רבן", "בטלין", "משום", "שנאמר", "(תהלים", "יט,", "ט)", "פקודי", "ה'", "ישרים", "משמחי", "לב"]

def words : List String := paragraph10 ++ paragraph11
abbrev afflictions : List String := ["אכילה", "שתיה", "סיכה", "נעילת הסנדל", "תשמיש המטה"]
abbrev mayRead (accustomedPlace sadMatter : Bool) := !accustomedPlace || sadMatter

theorem textualCase  :
    ((words.drop 8).take 8 = ["אסור", "באכילה", "ובשתיה", "ובסיכה", "ובנעילת", "הסנדל", "ובתשמיש", "המטה"]) ∧
    (afflictions.length = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a s : Bool) :
    ((words.drop 28).take 6 = ["קורא", "הוא", "במקום", "שאינו", "רגיל", "לקרות"] ∧
     (words.drop 39).take 6 = ["וקורא", "בקינות", "באיוב", "ובדברים", "הרעים", "שבירמיה"]) ∧
    (mayRead a s = false ↔ a = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> decide

end Talmud.NinthOfAvLikeAMourner
