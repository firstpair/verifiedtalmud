import VerifiedTalmud.Catalog
/-! 33b:9. The local spelling is Eliezer son of Rabbi Shimon, indexed with Elazar son of Shimon. Track the transition from needing a branch to having one, conditional on removing enough berries. Under Rav Ashi’s food purpose, apply Abaye and Rava’s objection about an inevitable result. With sufficient picking, only the prior availability of another fit branch removes the need to prepare this one. -/
namespace Talmud.AnotherMyrtleAndPreparation
open Catalog

def words : List String := ["ת\"ר", "אין", "ממעטין", "ביום", "טוב", "משום", "ר'", "אליעזר", "בר'", "שמעון", "אמרו", "ממעטין", "והא", "קא", "מתקן", "מנא", "ביו\"ט"]

def context33bp9 : List String := ["ת\"ר", "אין", "ממעטין", "ביום", "טוב", "משום", "ר'", "אליעזר", "בר'", "שמעון", "אמרו", "ממעטין", "והא", "קא", "מתקן", "מנא", "ביו\"ט"]
def context33bp10 : List String := ["אמר", "רב", "אשי", "כגון", "שלקטן", "לאכילה", "ור'", "אליעזר", "בר'", "שמעון", "סבר", "לה", "כאבוה", "דאמר", "דבר", "שאין", "מתכוין", "מותר"]
def context33bp11 : List String := ["והא", "אביי", "ורבא", "דאמרי", "תרוייהו", "מודה", "ר\"ש", "בפסיק", "רישיה", "ולא", "ימות"]
def context33bp12 : List String := ["הב\"ע", "דאית", "ליה", "הושענא", "אחריתי"]
def completes (other enough : Bool) := !other && enough
def obstacle (food other enough : Bool) := !food || completes other enough
def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shimon» then decide ((context33bp9.drop 6).take 4 = ["ר'", "אליעזר", "בר'", "שמעון"]) else
  if p = «rav-ashi» then decide ((context33bp10.drop 1).take 5 = ["רב", "אשי", "כגון", "שלקטן", "לאכילה"]) else
  if p = «abaye» then decide ((context33bp11.drop 0).take 2 = ["והא", "אביי"]) else
  if p = «rava» then decide ((context33bp11.drop 2).take 3 = ["ורבא", "דאמרי", "תרוייהו"]) else
  if p = «shimon-bar-yochai» then decide ((context33bp11.drop 5).take 6 = ["מודה", "ר\"ש", "בפסיק", "רישיה", "ולא", "ימות"]) else
  false

theorem textualCase (other enough : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 1).take 4 = ["אין", "ממעטין", "ביום", "טוב"] ∧
     (words.drop 10).take 2 = ["אמרו", "ממעטין"]) ∧
    (completes other enough = true ↔ other = false ∧ enough = true) := by
  refine ⟨by decide, ?_⟩
  cases other <;> cases enough <;> decide

theorem consequence (food other : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 12).take 5 = ["והא", "קא", "מתקן", "מנא", "ביו\"ט"]) ∧
    (((context33bp12.drop 1).take 4 = ["דאית", "ליה", "הושענא", "אחריתי"]) ∧ (obstacle food other true = false ↔ food = true ∧ other = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases food <;> cases other <;> decide

end Talmud.AnotherMyrtleAndPreparation
