import VerifiedTalmud.Catalog
/-! 71b:10–11. The first flag marks that the vow shuts her in, the second that he claims another reason. He divorces her and pays her marriage contract because he locks her in, but if he claims it is for another reason he is permitted. The flags are as before. If he makes the vow void on condition that she repeat private words or fill and pour into the refuse heap, he must divorce her and pay, exactly when the condition harms her and he has no other reason. -/
namespace Talmud.VowAgainstTheHouseOfMourning
open Catalog

def paragraph10 : List String := ["המדיר", "את", "אשתו", "שלא", "תלך", "לבית", "האבל", "או", "לבית", "המשתה", "יוציא", "ויתן", "כתובה", "מפני", "שנועל", "בפניה", "ואם", "היה", "טוען", "משום", "דבר", "אחר", "רשאי"]
def paragraph11 : List String := ["אמר", "לה", "ע\"מ", "שתאמרי", "לפלוני", "מה", "שאמרת", "לי", "או", "מה", "שאמרתי", "לך", "או", "שתהא", "ממלאה", "ומערה", "לאשפה", "יוציא", "ויתן", "כתובה:"]

def words : List String := paragraph10 ++ paragraph11
abbrev mustDivorce (harmsHer otherReason : Bool) : Bool := harmsHer && !otherReason

theorem textualCase (h : Bool) :
    ((words.drop 13).take 10 = ["מפני", "שנועל", "בפניה", "ואם", "היה", "טוען", "משום", "דבר", "אחר", "רשאי"]) ∧
    (mustDivorce true false = true ∧ mustDivorce h true = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    ((words.drop 35).take 5 = ["או", "שתהא", "ממלאה", "ומערה", "לאשפה"]) ∧
    (mustDivorce h false = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.VowAgainstTheHouseOfMourning
