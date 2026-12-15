import VerifiedTalmud.Catalog
/-! 10a:9–10. The first flag marks a pause between the blasts, the second Rabbi Yehuda’s view. It follows Rabbi Yehuda: with a pause the obligation is not met. The Sage who said it, Rav Kahana, is left unnamed (several catalog entries). The flags are as above. Rabbi Yoḥanan says one who heard nine blasts spread over nine hours of the day fulfilled the obligation; on that view a pause does not matter. -/
namespace Talmud.NoPauseBetweenTheBlasts
open Catalog

def paragraph9 : List String := ["כמאן", "אזלא", "הא", "דאמר", "רב", "כהנא", "אין", "בין", "תקיעה", "לתרועה", "ולא", "כלום", "כמאן", "כרבי", "יהודה", "פשיטא"]
def paragraph10 : List String := ["מהו", "דתימא", "אפילו", "כרבנן", "אתיא", "ולאפוקי", "מדרבי", "יוחנן", "דאמר", "שמע", "תשע", "תקיעות", "בתשע", "שעות", "ביום", "יצא", "קמ\"ל"]

def words : List String := paragraph9 ++ paragraph10
abbrev fulfilled (pauseBetween followsYehuda : Bool) : Bool := !pauseBetween || !followsYehuda

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 13).take 2 = ["כרבי", "יהודה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 22).take 3 = ["מדרבי", "יוחנן", "דאמר"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 6 = ["אין", "בין", "תקיעה", "לתרועה", "ולא", "כלום"]) ∧
    (fulfilled p true = !p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 25).take 7 = ["שמע", "תשע", "תקיעות", "בתשע", "שעות", "ביום", "יצא"]) ∧
    (fulfilled p false = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.NoPauseBetweenTheBlasts
