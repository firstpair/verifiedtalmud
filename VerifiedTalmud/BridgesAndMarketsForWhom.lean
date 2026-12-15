import VerifiedTalmud.Catalog
/-! 2b:8–9. The flags mark the nations’ claim and that the deeds served their own needs. They claim they built bridges and conquered cities only for Israel’s sake. The flags are as before. Everything they did was for their own needs, bridges for tolls and markets for harlots, so their claim fails. -/
namespace Talmud.BridgesAndMarketsForWhom
open Catalog

def paragraph8 : List String := ["אמר", "להם", "הקב\"ה", "במאי", "עסקתם", "אומרים", "לפניו", "רבש\"ע", "הרבה", "גשרים", "גשרנו", "הרבה", "כרכים", "כבשנו", "הרבה", "מלחמות", "עשינו", "וכולם", "לא", "עשינו", "אלא", "בשביל", "ישראל", "כדי", "שיתעסקו", "בתורה"]
def paragraph9 : List String := ["אמר", "להם", "הקב\"ה", "כל", "מה", "שעשיתם", "לצורך", "עצמכם", "עשיתם", "תקנתם", "גשרים", "ליטול", "מהם", "מכס", "כרכים", "לעשות", "בהם", "אנגריא", "מלחמות", "אני", "עשיתי", "שנאמר", "(שמות", "טו,", "ג)", "ה'", "איש", "מלחמה", "כלום", "יש", "בכם", "מגיד", "זאת", "שנאמר", "(ישעיהו", "מג,", "ט)", "מי", "בכם", "יגיד", "זאת", "ואין", "זאת", "אלא", "תורה", "שנאמר", "וזאת", "התורה", "אשר", "שם", "משה", "מיד", "יצאו", "מלפניו", "בפחי", "נפש"]

def words : List String := paragraph8 ++ paragraph9
abbrev forIsrael (claimed forOwnNeeds : Bool) : Bool := claimed && !forOwnNeeds

theorem textualCase  :
    ((words.drop 17).take 6 = ["וכולם", "לא", "עשינו", "אלא", "בשביל", "ישראל"]) ∧
    (forIsrael true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    ((words.drop 29).take 6 = ["כל", "מה", "שעשיתם", "לצורך", "עצמכם", "עשיתם"]) ∧
    (forIsrael c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.BridgesAndMarketsForWhom
