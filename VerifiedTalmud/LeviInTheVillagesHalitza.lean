import VerifiedTalmud.Catalog
/-! 105a:8–10. The first flag says the order is indispensable, the second that the removal came first. Whichever she did first, what she did is done. The first flag says the verse requires the thing (a hand, or saliva), the second that she has it. The verse says neither, so both may perform ḥalitza. -/
namespace Talmud.LeviInTheVillagesHalitza
open Catalog

def paragraph8 : List String := ["והא", "בעינן", "כסדרן", "כסדרן", "לא", "מעכבא", "הוא", "סבר", "דחויי", "קא", "מדחי", "ליה", "נפק", "דק", "ואשכח", "דתניא", "בין", "שהקדים", "חליצה", "לרקיקה", "בין", "שהקדים", "רקיקה", "לחליצה", "מה", "שעשה", "עשוי"]
def paragraph9 : List String := ["לוי", "נפק", "לקרייתא", "בעו", "מינה", "גידמת", "מהו", "שתחלוץ", "יבמה", "שרקקה", "דם", "מהו", "(דניאל", "י,", "כא)", "אבל", "אגיד", "לך", "את", "הרשום", "בכתב", "אמת", "מכלל", "דאיכא", "כתב", "שאינו", "אמת"]
def paragraph10 : List String := ["לא", "הוה", "בידיה", "אתא", "שאיל", "בי", "מדרשא", "אמרו", "ליה", "מי", "כתיב", "וחלצה", "ביד", "ומי", "כתיב", "וירקה", "רוק"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev orderValid (indispensable removalFirst : Bool) : Bool := !indispensable || removalFirst
abbrev halitzaValid (verseRequires hasIt : Bool) : Bool := !verseRequires || hasIt

def inPassage (p : Person) : Bool :=
  if p = «levi-b-sisi» then decide ((words.drop 27).take 3 = ["לוי", "נפק", "לקרייתא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «levi-b-sisi» = true ∧
     (words.drop 16).take 11 = ["בין", "שהקדים", "חליצה", "לרקיקה", "בין", "שהקדים", "רקיקה", "לחליצה", "מה", "שעשה", "עשוי"]) ∧
    (orderValid false r = true ∧ orderValid true false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (h : Bool) :
    (inPassage «levi-b-sisi» = true ∧
     (words.drop 63).take 8 = ["מי", "כתיב", "וחלצה", "ביד", "ומי", "כתיב", "וירקה", "רוק"]) ∧
    (halitzaValid false h = true ∧ halitzaValid true false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.LeviInTheVillagesHalitza
