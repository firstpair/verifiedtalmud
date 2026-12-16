import VerifiedTalmud.Catalog
/-! 102b:12–16. Represent the change in personal rights from meal offering to sin offering by the same increment for each priest. The claimant disputes the argument from a gain shared equally. Both replies end with an invitation to perform the relevant service and eat. The service verb changes between the two verses. -/
namespace Talmud.EqualClaimsAndTheServiceRequirement
open Catalog

def paragraph12 : List String := ["הרי", "הוא", "אומר", "(ויקרא", "ז,", "ט)", "לכהן", "המקריב", "אותה", "לו", "תהיה", "בא", "הקרב", "ואכול"]
def paragraph13 : List String := ["תן", "לי", "מחטאת", "ישראל", "ואוכל"]
def paragraph14 : List String := ["א\"ל", "ומה", "במקום", "שהורע", "כחי", "במנחתי", "דחיתיך", "ממנחת", "ישראל", "מקום", "שיפה", "כחי", "בחטאתי", "אינו", "דין", "שאדיחך", "מחטאת", "ישראל"]
def paragraph15 : List String := ["א\"ל", "ומה", "אם", "שדחיתני", "ממנחת", "ישראל", "שכשם", "שהורע", "כחך", "כך", "הורע", "כחי", "תדחיני", "מחטאת", "ישראל", "שכשם", "שיפה", "כחך", "כך", "יפה", "כחי"]
def paragraph16 : List String := ["הרי", "הוא", "אומר", "(ויקרא", "ו,", "יט)", "הכהן", "המחטא", "אותה", "יאכלנה", "בא", "חטא", "ואכול"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
abbrev relative118 (mine yours : Nat) := mine - yours

theorem textualCase (a b k : Nat) :
    ((words.drop 6).take 5 = ["לכהן", "המקריב", "אותה", "לו", "תהיה"] ∧
     (words.drop 14).take 5 = ["תן", "לי", "מחטאת", "ישראל", "ואוכל"] ∧
     (words.drop 28).take 4 = ["מקום", "שיפה", "כחי", "בחטאתי"]) ∧
    (relative118 (a + k) (b + k) = relative118 a b) := by
  refine ⟨by decide, ?_⟩
  unfold relative118
  omega

theorem consequence  :
    ((words.drop 52).take 6 = ["שכשם", "שיפה", "כחך", "כך", "יפה", "כחי"] ∧
     (words.drop 64).take 7 = ["הכהן", "המחטא", "אותה", "יאכלנה", "בא", "חטא", "ואכול"]) ∧
    (paragraph12.getLast? = paragraph16.getLast? ∧ paragraph12[12]? = some "הקרב" ∧ paragraph16[11]? = some "חטא") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EqualClaimsAndTheServiceRequirement
