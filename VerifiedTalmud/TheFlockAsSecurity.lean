import VerifiedTalmud.Catalog
/-! 16b:4. Abaye distinguishes the arrangements by who bears accidental loss and depreciation. When loss falls on the recipient, a guaranteed return produces the cited interest objection. Rava keeps risk with the recipient in both examples. In the firstborn case the unpaid investor may reach the offspring if the original flock cannot be found. That security can coexist with the risk assignment. -/
namespace Talmud.TheFlockAsSecurity
open Catalog

def words : List String := ["ורמינהו", "אין", "מקבלין", "צאן", "ברזל", "מישראל", "מפני", "שהוא", "רבית", "אלמא", "ברשותא", "דמקבל", "קיימא"]
def context16bp5 : List String := ["אמר", "אביי", "לא", "קשיא", "הא", "דקביל", "עליה", "אונסא", "וזולא", "והא", "דלא", "קביל", "עליה", "אונסא", "וזולא"]
def context16bp8 : List String := ["אלא", "אמר", "רבא", "אידי", "ואידי", "דלא", "קביל", "עליה", "אונסא", "וזולא", "והכא", "גבי", "בכורה", "היינו", "טעמא", "דאילו", "אתי", "עובד", "כוכבים", "בעי", "זוזי", "ולא", "יהיב", "ליה", "תפיס", "לה", "לבהמה", "ואי", "לא", "משכח", "לה", "לבהמה", "תפיס", "ולדות", "דידה", "והרי", "יד", "עובד", "כוכבים", "באמצע", "וכל", "יד", "עובד", "כוכבים", "באמצע", "פטורה", "מן", "הבכורה:"]
def context16bp3 : List String := ["גמ׳", "למימרא", "דכיון", "דלא", "נקט", "מרא", "זוזי", "ברשותא", "דמרא", "קיימא"]


def riskOnRecipient (ownerCoversLoss : Bool) := !ownerCoversLoss
def retainedClaim (unpaid parentsAvailable : Bool) := unpaid && !parentsAvailable

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context16bp5.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rava» then decide ((context16bp8.drop 1).take 2 = ["אמר", "רבא"]) else
  false

theorem risk (ownerPays : Bool) :
    (inPassage «abaye» = true ∧
     (context16bp3.drop 7).take 3 = ["ברשותא", "דמרא", "קיימא"] ∧
     (words.drop 1).take 8 = ["אין", "מקבלין", "צאן", "ברזל", "מישראל", "מפני", "שהוא", "רבית"]) ∧
    (riskOnRecipient ownerPays ≠ riskOnRecipient (!ownerPays) ∧ riskOnRecipient false = true) := by
  refine ⟨by decide, ?_⟩
  cases ownerPays <;> decide

theorem security (due parents : Bool) :
    (inPassage «rava» = true ∧
     (context16bp8.drop 32).take 3 = ["תפיס", "ולדות", "דידה"] ∧
     (words.drop 9).take 4 = ["אלמא", "ברשותא", "דמקבל", "קיימא"]) ∧
    ((riskOnRecipient false && retainedClaim due parents) = true ↔ due = true ∧ parents = false) := by
  refine ⟨by decide, ?_⟩
  cases due <;> cases parents <;> decide

end Talmud.TheFlockAsSecurity
