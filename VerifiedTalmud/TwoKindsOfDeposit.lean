import VerifiedTalmud.Catalog
/-! 48a:6–7. It speaks of a worker’s wage the employer took back and then deposited with him again, so it denies an actual item. The first flag is that it was taken back; the second that it was deposited again. There are two kinds of deposit: an ordinary one, and one taken back and deposited again; without the redeposit the second kind does not arise. -/
namespace Talmud.TwoKindsOfDeposit
open Catalog

def paragraph6 : List String := ["אמר", "ליה", "רב", "פפא", "לרבא", "אימא", "מעושק", "הוא", "דהדר", "קרא", "הכא", "במאי", "עסקינן", "כגון", "שנטלו", "ממנו", "וחזרו", "והפקידו", "אצלו"]
def paragraph7 : List String := ["היינו", "פקדון", "תרי", "גוני", "פקדון"]

def words : List String := paragraph6 ++ paragraph7
abbrev retakenDeposit (tookBack redeposited : Bool) := tookBack && redeposited

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 4 = ["אמר", "ליה", "רב", "פפא"]) else
  if p = «rava» then decide ((words.drop 4).take 1 = ["לרבא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 13).take 6 = ["כגון", "שנטלו", "ממנו", "וחזרו", "והפקידו", "אצלו"]) ∧
    (retakenDeposit true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 19).take 5 = ["היינו", "פקדון", "תרי", "גוני", "פקדון"]) ∧
    (retakenDeposit t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TwoKindsOfDeposit
