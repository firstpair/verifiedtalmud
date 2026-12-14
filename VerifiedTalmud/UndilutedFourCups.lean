import VerifiedTalmud.Catalog
/-! 108b:2–3. Count drinking undiluted, drinking all at once, and sharing with the household. The first flag asks about the aspect of freedom, as against the duty of wine. -/
namespace Talmud.UndilutedFourCups
open Catalog

def paragraph2 : List String := ["א\"ר", "יהודה", "אמר", "שמואל", "ארבעה", "כוסות", "הללו", "צריך", "שיהא", "בהן", "כדי", "מזיגת", "כוס", "יפה", "שתאן", "חי", "יצא", "שתאן", "בבת", "אחת", "יצא", "השקה", "מהן", "לבניו", "ולבני", "ביתו", "יצא"]
def paragraph3 : List String := ["שתאן", "חי", "יצא", "אמר", "רבא", "ידי", "יין", "יצא", "ידי", "חירות", "לא", "יצא"]

def words : List String := paragraph2 ++ paragraph3
abbrev fulfils (freedomAspect diluted : Bool) := !freedomAspect || diluted

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 3 = ["יהודה", "אמר", "שמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 2).take 3 = ["אמר", "שמואל", "ארבעה"]) else
  if p = «rava» then decide ((words.drop 30).take 3 = ["אמר", "רבא", "ידי"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 14).take 13 = ["שתאן", "חי", "יצא", "שתאן", "בבת", "אחת", "יצא", "השקה", "מהן", "לבניו", "ולבני", "ביתו", "יצא"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (d : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 32).take 7 = ["ידי", "יין", "יצא", "ידי", "חירות", "לא", "יצא"]) ∧
    (fulfils false d = true ∧ (fulfils true d = true ↔ d = true)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.UndilutedFourCups
