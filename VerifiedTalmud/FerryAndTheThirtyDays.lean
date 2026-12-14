import VerifiedTalmud.Catalog
/-! 2b:12–14. The flags record whether he arrived in time, whether he was held back by duress, and whether duress excuses the condition. Shmuel says reaching the other bank is not called arriving, so the bill takes effect though he was held back. The same definition with duress never excusing. Rava reasons from virtuous and licentious women: either way the condition must stand as stated, so the bill takes effect exactly when he did not arrive. -/
namespace Talmud.FerryAndTheThirtyDays
open Catalog

def paragraph12 : List String := ["אלא", "מהא", "דההוא", "דאמר", "להו", "אי", "לא", "אתינא", "מיכן", "ועד", "תלתין", "יומין", "ליהוי", "גיטא", "אתא", "בסוף", "תלתין", "יומין", "ופסקיה", "מברא", "אמר", "להו", "חזו", "דאתאי", "חזו", "דאתאי", "אמר", "שמואל", "לאו", "שמיה", "מתיא"]
def paragraph13 : List String := ["ודלמא", "אונסא", "דשכיח", "שאני", "דכיון", "דאיבעי", "ליה", "לאתנויי", "ולא", "אתני", "איהו", "דאפסיד", "אנפשיה"]
def paragraph14 : List String := ["אלא", "רבא", "סברא", "דנפשיה", "קאמר", "משום", "צנועות", "ומשום", "פרוצות", "משום", "צנועות", "דאי", "אמרת", "לא", "להוי", "גט"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev divorced (arrived duress duressExcuses : Bool) := !arrived && !(duress && duressExcuses)

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 26).take 2 = ["אמר", "שמואל"]) else
  if p = «rava» then decide ((words.drop 44).take 2 = ["אלא", "רבא"]) else
  false

theorem textualCase (d e : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 28).take 3 = ["לאו", "שמיה", "מתיא"]) ∧
    (divorced false true false = true ∧ divorced true d e = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases e <;> decide

theorem consequence (a d : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 49).take 4 = ["משום", "צנועות", "ומשום", "פרוצות"]) ∧
    (divorced a d false = !a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases d <;> decide

end Talmud.FerryAndTheThirtyDays
