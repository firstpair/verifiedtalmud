import VerifiedTalmud.Catalog
/-! 31a:12–13. At an even price the direction of the vow determines whose benefit matters. A slow sale favors only the seller and a keen sale only the buyer. All four requirements force an ordinary market. The inspection case is assigned to a keen market with benefit to the buyer alone. There an equal-price purchase already avoids benefit to the seller and cannot explain the mishna’s insistence on a discount. -/
namespace Talmud.WhoGainsFromAFairPrice
open Catalog

def paragraph12 : List String := ["אם", "כן", "אימא", "רישא", "לוקח", "ביותר", "ועוד", "אימא", "סיפא", "שישראל", "נהנין", "לי", "[לוקח", "בפחות]", "ומוכר", "ביותר", "ואי", "בזבינא", "דרמי", "על", "אפיה", "אפילו", "שוה", "בשוה"]
def paragraph13 : List String := ["סיפא", "בזבינא", "חריפא", "אי", "הכי", "לוקח", "בפחות", "אפילו", "שווה", "בשווה", "אלא"]

def words : List String := paragraph12 ++ paragraph13
def context31ap10 : List String := ["גמ׳", "אמר", "שמואל", "הלוקח", "כלי", "מן", "האומן", "לבקרו", "ונאנס", "בידו", "חייב", "אלמא", "קסבר", "הנאת", "לוקח", "היא"]
def context31ap9 : List String := ["מתני׳", "שאיני", "נהנה", "מישראל", "לוקח", "ביותר", "ומוכר", "בפחות", "שישראל", "נהנין", "לי", "לוקח", "בפחות", "ומוכר", "ביותר", "ואין", "שומעין", "לו", "שאיני", "נהנה", "להן", "והן", "לי", "יהנה", "לנוכרים"]
def context31bp1 : List String := ["מתניתין", "בזבינא", "מיצעא", "ודשמואל", "בזבינא", "חריפא"]
inductive Demand where
  | slow | ordinary | keen
  deriving DecidableEq
def buyerGains (d : Demand) := d != .slow
def sellerGains (d : Demand) := d != .keen
def mustAdjust (d : Demand) (buying vowTakerCannotGain : Bool) :=
  if buying == vowTakerCannotGain then buyerGains d else sellerGains d
def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((context31ap10.drop 1).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase (d : Demand) :
    ((words.drop 2).take 4 = ["אימא", "רישא", "לוקח", "ביותר"] ∧
     (words.drop 9).take 7 = ["שישראל", "נהנין", "לי", "[לוקח", "בפחות]", "ומוכר", "ביותר"] ∧
     (words.drop 16).take 8 = ["ואי", "בזבינא", "דרמי", "על", "אפיה", "אפילו", "שוה", "בשוה"]) ∧
    (((context31ap9.drop 1).take 7 = ["שאיני", "נהנה", "מישראל", "לוקח", "ביותר", "ומוכר", "בפחות"]) ∧ ((mustAdjust d true true = true ∧ mustAdjust d false true = true ∧ mustAdjust d true false = true ∧ mustAdjust d false false = true) ↔ d = .ordinary)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Demand) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 24).take 11 = ["סיפא", "בזבינא", "חריפא", "אי", "הכי", "לוקח", "בפחות", "אפילו", "שווה", "בשווה", "אלא"]) ∧
    (((context31ap10.drop 13).take 3 = ["הנאת", "לוקח", "היא"] ∧ (context31bp1.drop 0).take 6 = ["מתניתין", "בזבינא", "מיצעא", "ודשמואל", "בזבינא", "חריפא"]) ∧ ((buyerGains d = true ∧ sellerGains d = false) ↔ d = .keen ∧ mustAdjust d true false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.WhoGainsFromAFairPrice
