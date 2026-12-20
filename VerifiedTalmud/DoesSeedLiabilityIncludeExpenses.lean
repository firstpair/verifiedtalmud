import VerifiedTalmud.Catalog
/-! 93b:8–9, 93b:10. In the proposed dispute about inedible garden seed, assign the broader liability to Rabban Shimon ben Gamliel as the later speaker. The increase is exactly the planting cost. Take a unit price and a positive cost. Both proposed measures pay something for the inedible seed. A contrast with no payment for flax alone cannot decide the measure. The discussion seeks other evidence. -/
namespace Talmud.DoesSeedLiabilityIncludeExpenses
open Catalog

def paragraph8 : List String := ["אלא", "לאו", "הוצאה", "איכא", "בינייהו", "מר", "סבר", "דמי", "זרע", "ומ\"ס", "אף", "הוצאה"]
def paragraph9 : List String := ["ממאי", "דלמא", "איפכא", "הא", "לא", "קשיא", "כל", "תנא", "בתרא", "לטפויי", "מילתא", "קא", "אתי"]
def paragraph10 : List String := ["ודלמא", "כולה", "רשב\"ג", "היא", "וחסורי", "מחסרא", "והכי", "קתני", "המוכר", "פירות", "לחבירו", "וזרען", "ולא", "צמחו", "אפילו", "זרע", "פשתן", "אינו", "חייב", "באחריותן", "(הא", "זרעוני", "גינה", "שאינן", "נאכלין", "חייב", "באחריותן)", "דברי", "רשב\"ג", "שרשב\"ג", "אומר", "(זרע", "פשתן", "הוא", "דאינו", "חייב", "באחריותן", "הא)", "זרעוני", "גינה", "שאינן", "נאכלין", "חייב", "באחריותן"]
def context93bp6 : List String := ["הי", "רבן", "שמעון", "בן", "גמליאל", "אילימא", "רשב\"ג", "דמתני'", "דתנן", "המוכר", "פירות", "לחבירו", "וזרען", "ולא", "צמחו", "ואפילו", "זרע", "פשתן", "אינו", "חייב", "באחריותן", "(הא", "זרעוני", "גינה", "שאינן", "נאכלין", "חייב", "באחריותן)"]
def context93bp12 : List String := ["רשב\"ג", "אומר", "נותן", "לו", "דמי", "בושתו", "ודמי", "בושת", "אורחיו", "וכן", "היה", "רבן", "שמעון", "בן", "גמליאל", "אומר", "מנהג", "גדול", "היה", "בירושלים", "המוסר", "סעודה", "לחברו", "וקלקלה", "נותן", "לו", "דמי", "בשתו", "ודמי", "בושת", "אורחיו"]
def words : List String := paragraph8 ++ paragraph9 ++ paragraph10

def refund (price expense : Nat) (includeCost : Bool) := price + if includeCost then expense else 0

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((context93bp6.drop 1).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem addition (p e : Nat) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 5).take 7 = ["מר", "סבר", "דמי", "זרע", "ומ\"ס", "אף", "הוצאה"] ∧
     (words.drop 18).take 7 = ["כל", "תנא", "בתרא", "לטפויי", "מילתא", "קא", "אתי"]) ∧
    (refund p e true - refund p e false = e ∧ (refund p e false < refund p e true ↔ 0 < e)) := by
  refine ⟨by decide, ?_⟩
  simp [refund] <;> omega

theorem singleSpeaker (cost : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (context93bp12.drop 4).take 5 = ["דמי", "בושתו", "ודמי", "בושת", "אורחיו"] ∧
     (words.drop 25).take 6 = ["ודלמא", "כולה", "רשב\"ג", "היא", "וחסורי", "מחסרא"] ∧
     (words.drop 63).take 6 = ["זרעוני", "גינה", "שאינן", "נאכלין", "חייב", "באחריותן"]) ∧
    (0 < refund 1 1 cost ∧ refund 1 1 true ≠ refund 1 1 false) := by
  refine ⟨by decide, ?_⟩
  cases cost <;> decide

end Talmud.DoesSeedLiabilityIncludeExpenses
