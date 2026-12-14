import VerifiedTalmud.Catalog
/-! 10a:16–18. Three: Monday, Thursday and Monday, one fast on each. So as not to raise market prices; the order is Monday, Thursday, Monday. -/
namespace Talmud.IndividualsFastMondayThursdayMonday
open Catalog

def paragraph16 : List String := ["מתני׳", "הגיע", "י\"ז", "במרחשון", "ולא", "ירדו", "גשמים", "התחילו", "היחידים", "מתענין", "ג'", "תעניות", "אוכלין", "ושותין", "משחשיכה", "ומותרין", "במלאכה", "וברחיצה", "ובסיכה", "ובנעילת", "הסנדל", "ובתשמיש", "המטה", "הגיע", "ר\"ח", "כסליו", "ולא", "ירדו", "גשמים", "ב\"ד", "גוזרין", "שלש", "תעניות", "על", "הצבור", "אוכלין", "ושותין", "משחשיכה", "ומותרין", "במלאכה", "וברחיצה", "ובסיכה", "ובנעילת", "הסנדל", "ובתשמיש", "המטה:"]
def paragraph17 : List String := ["גמ׳", "מאן", "יחידים", "אמר", "רב", "הונא", "רבנן", "ואמר", "רב", "הונא", "יחידים", "מתענין", "שלשה", "תעניות", "שני", "וחמישי", "ושני"]
def paragraph18 : List String := ["מאי", "קמשמע", "לן", "תנינא", "אין", "גוזרין", "תענית", "על", "הצבור", "בתחילה", "בחמישי", "שלא", "להפקיע", "את", "השערים", "אלא", "שלש", "תעניות", "הראשונות", "שני", "וחמישי", "ושני"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev fasts (mon thu mon2 : Nat) := mon + thu + mon2
abbrev publicStartOk (thursday startOfSeries : Bool) := !(thursday && startOfSeries)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 49).take 4 = ["אמר", "רב", "הונא", "רבנן"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-huna» = true ∧
     (words.drop 56).take 7 = ["יחידים", "מתענין", "שלשה", "תעניות", "שני", "וחמישי", "ושני"]) ∧
    (fasts 1 1 1 = n → n = 3) := by
  refine ⟨by decide, ?_⟩
  unfold fasts
  omega

theorem consequence (s : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 67).take 7 = ["אין", "גוזרין", "תענית", "על", "הצבור", "בתחילה", "בחמישי"]) ∧
    (publicStartOk true s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.IndividualsFastMondayThursdayMonday
