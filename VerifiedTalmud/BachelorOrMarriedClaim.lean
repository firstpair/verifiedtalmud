import VerifiedTalmud.Catalog
/-! 10a:9–10. The flag records a man who has been married before. A bachelor who makes the claim is the one punished. The flag records that the man turned aside in the dark. Rabban Gamliel has namesakes and is not linked. -/
namespace Talmud.BachelorOrMarriedClaim
open Catalog

def paragraph9 : List String := ["והא", "רב", "נחמן", "הוא", "דאמר", "מהימן", "מהימן", "ומסבינן", "ליה", "כופרי", "רב", "אחאי", "משני", "כאן", "בבחור", "כאן", "בנשוי"]
def paragraph10 : List String := ["ההוא", "דאתא", "לקמיה", "דרבן", "גמליאל", "אמר", "ליה", "פתח", "פתוח", "מצאתי", "אמר", "ליה", "שמא", "הטיתה", "אמשול", "לך", "משל", "למה", "הדבר", "דומה", "לאדם", "שהיה", "מהלך", "באישון", "לילה", "ואפילה", "היטה", "מצאו", "פתוח", "לא", "היטה", "מצאו", "נעול"]

def words : List String := paragraph9 ++ paragraph10
abbrev believed (married : Bool) := married
abbrev foundOpen (tilted : Bool) := tilted

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 1).take 2 = ["רב", "נחמן"]) else
  if p = «rav-achai» then decide ((words.drop 10).take 2 = ["רב", "אחאי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-achai» = true ∧
     (words.drop 13).take 4 = ["כאן", "בבחור", "כאן", "בנשוי"]) ∧
    (believed m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-achai» = true ∧
     (words.drop 43).take 7 = ["היטה", "מצאו", "פתוח", "לא", "היטה", "מצאו", "נעול"]) ∧
    (foundOpen t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.BachelorOrMarriedClaim
