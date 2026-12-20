import VerifiedTalmud.Catalog
/-! 124a:1, 124a:3. Limit this comparison to enhancement arising without the heirs’ work or feed expenditure. Treat an increase produced by the heirs separately. In Rabbi’s account use one choice for both sides of the estate. For fixed ordinary shares, renouncing the premium changes receipts and liabilities by one share each. -/
namespace Talmud.DoubleShareInAutomaticGain
open Catalog

def paragraph1 : List String := ["אף", "מוחכרת", "ומושכרת", "שבחא", "דממילא", "קא", "אתי", "דלא", "חסרי", "בה", "מזוני"]
def paragraph3 : List String := ["ירשו", "שטר", "חוב", "בכור", "נוטל", "פי", "שנים", "יצא", "עליהן", "שטר", "חוב", "בכור", "נותן", "פי", "שנים", "ואם", "אמר", "איני", "נותן", "ואיני", "נוטל", "רשאי"]
def context123bp12 : List String := ["הא", "קא", "משמע", "לן", "דמוחכרת", "ומושכרת", "דומיא", "דרועה", "באפר", "מה", "רועה", "באפר", "שבחא", "דממילא", "קא", "אתי", "ולא", "קא", "חסרי", "בה", "מזונא"]
def context124ap2 : List String := ["מני", "ר'", "היא", "דתניא", "אין", "בכור", "נוטל", "פי", "שנים", "בשבח", "ששבחו", "נכסים", "לאחר", "מיתת", "אביהן", "רבי", "אומר", "אומר", "אני", "בכור", "נוטל", "פי", "שנים", "בשבח", "ששבחו", "נכסים", "לאחר", "מיתת", "אביהן", "אבל", "לא", "בשבח", "שהשביחו", "יתומים", "לאחר", "מיתת", "אביהן"]
def words : List String := paragraph1 ++ paragraph3

def units (accepts : Bool) (share : Nat) := if accepts then 2*share else share
def qualifying (automatic fedByHeirs : Bool) := automatic && !fedByHeirs

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((context124ap2.drop 15).take 2 = ["רבי", "אומר"]) else
  false

theorem cow (automatic costs : Bool) :
    (inPassage «rabi» = true ∧
     (context123bp12.drop 4).take 5 = ["דמוחכרת", "ומושכרת", "דומיא", "דרועה", "באפר"] ∧
     (context124ap2.drop 29).take 5 = ["אבל", "לא", "בשבח", "שהשביחו", "יתומים"] ∧
     (words.drop 0).take 11 = ["אף", "מוחכרת", "ומושכרת", "שבחא", "דממילא", "קא", "אתי", "דלא", "חסרי", "בה", "מזוני"]) ∧
    ((qualifying automatic costs = true ↔ automatic = true ∧ costs = false)) := by
  refine ⟨by decide, ?_⟩
  cases automatic <;> cases costs <;> decide

theorem pairedChoice (a d : Nat) (accept : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 14).take 4 = ["בכור", "נוטל", "פי", "שנים"] ∧
     (words.drop 22).take 4 = ["בכור", "נותן", "פי", "שנים"] ∧
     (words.drop 28).take 5 = ["איני", "נותן", "ואיני", "נוטל", "רשאי"]) ∧
    (units true a - units false a = a ∧ units true d - units false d = d ∧ units accept (a+d) = units accept a + units accept d) := by
  refine ⟨by decide, ?_⟩
  cases accept <;> simp [units] <;> omega

end Talmud.DoubleShareInAutomaticGain
