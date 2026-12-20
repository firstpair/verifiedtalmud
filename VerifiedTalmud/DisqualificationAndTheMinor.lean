import VerifiedTalmud.Catalog
/-! 45a:21. Compare the paired examples in this historical passage. At the specified age below majority, disqualification can operate while conferral cannot. Keep the two underlying qualifications independent. Assume the separate requirements for the adult offense and encode exemption for the minor. The text distinguishes effects on others from accountability of the child. -/
namespace Talmud.DisqualificationAndTheMinor
open Catalog

def words : List String := ["ופוסל", "ואינו", "מאכיל", "בתרומה", "ופוסל", "את", "הבהמה", "מע\"ג", "המזבח", "ונסקלת", "על", "ידו", "ואם", "בא", "על", "אחת", "מכל", "העריות", "האמורות", "בתורה", "מומתין", "על", "ידו", "והוא", "פטור"]
def context45ap19 : List String := ["מתני׳", "בן", "תשע", "שנים", "ויום", "אחד", "שבא", "על", "יבמתו", "קנאה", "ואין", "נותן", "גט", "עד", "שיגדיל"]


def effects (disqualifying conferring majority : Bool) :=
  (disqualifying, conferring && majority)
def responsibility (adultOffense minor : Bool) := (adultOffense,adultOffense && !minor)

theorem portion (d c : Bool) :
    ((context45ap19.drop 1).take 5 = ["בן", "תשע", "שנים", "ויום", "אחד"] ∧
     (context45ap19.drop 10).take 5 = ["ואין", "נותן", "גט", "עד", "שיגדיל"] ∧
     (words.drop 0).take 4 = ["ופוסל", "ואינו", "מאכיל", "בתרומה"]) ∧
    (effects d c false = (true,false) ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases c <;> decide

theorem liability (o m : Bool) :
    ((context45ap19.drop 1).take 5 = ["בן", "תשע", "שנים", "ויום", "אחד"] ∧
     (words.drop 20).take 5 = ["מומתין", "על", "ידו", "והוא", "פטור"]) ∧
    ((responsibility o m).1 ≠ (responsibility o m).2 ↔ o = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases m <;> decide

end Talmud.DisqualificationAndTheMinor
