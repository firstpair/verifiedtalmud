import VerifiedTalmud.Catalog
/-! 95b:10–11. A true flag means the giver spoke when she was already married. Abaye treats the husband as a buyer. If the giver spoke to a married woman, he meant the one after her to acquire and not the husband. -/
namespace Talmud.RemainderVersusHusband
open Catalog

def paragraph10 : List String := ["אזל", "רפרם", "אמר", "לשמעתא", "קמיה", "דרב", "אשי", "מי", "אמר", "אביי", "הכי", "והאמר", "אביי", "נכסי", "ליך", "ואחריך", "לפלוני", "עמדה", "וניסת", "בעל", "לוקח", "הוי", "ואין", "לאחריך", "במקום", "בעל", "כלום"]
def paragraph11 : List String := ["א\"ל", "התם", "דאמר", "לה", "כשהיא", "פנויה", "הכא", "דאמר", "לה", "כשהיא", "נשואה", "מאי", "קאמר", "לה", "אחריך", "ליקני", "בעל", "לא", "ליקני:"]

def words : List String := paragraph10 ++ paragraph11
abbrev husbandWins (saidWhenMarried : Bool) := !saidWhenMarried

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 9).take 1 = ["אביי"]) else
  if p = «rav-ashi» then decide ((words.drop 6).take 1 = ["אשי"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 19).take 8 = ["בעל", "לוקח", "הוי", "ואין", "לאחריך", "במקום", "בעל", "כלום"]) ∧
    (husbandWins false = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (m : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 28).take 10 = ["התם", "דאמר", "לה", "כשהיא", "פנויה", "הכא", "דאמר", "לה", "כשהיא", "נשואה"]) ∧
    (husbandWins m = true ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.RemainderVersusHusband
