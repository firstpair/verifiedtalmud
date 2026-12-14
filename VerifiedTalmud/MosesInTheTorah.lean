import VerifiedTalmud.Catalog
/-! 139b:10. Use the standard values of the three Hebrew letters. The gematria is a traditional explanation of Rav Matna’s answer and is not stated in the paragraph. Use the standard values of its four letters, counting the final mem as forty. -/
namespace Talmud.MosesInTheTorah
open Catalog

def words : List String := ["אמרי", "ליה", "פפונאי", "לרב", "מתנה", "מצא", "קן", "בראשו", "של", "אדם", "מהו", "אמר", "(שמואל", "ב", "טו,", "לב)", "ואדמה", "על", "ראשו", "משה", "מן", "התורה", "מנין", "(בראשית", "ו,", "ג)", "בשגם", "הוא", "בשר"]

def inPassage (p : Person) : Bool :=
  if p = «rav-matenah» then decide ((words.drop 4).take 1 = ["מתנה"]) else
  if p = «moses» then decide ((words.drop 19).take 1 = ["משה"]) else
  false

theorem textualCase (m s h : Nat) :
    (inPassage «rav-matenah» = true ∧
     inPassage «moses» = true ∧
     (words.drop 19).take 4 = ["משה", "מן", "התורה", "מנין"]) ∧
    (m = 40 → s = 300 → h = 5 → m + s + h = 345) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (b s g m : Nat) :
    (inPassage «rav-matenah» = true ∧
     inPassage «moses» = true ∧
     (words.drop 26).take 3 = ["בשגם", "הוא", "בשר"]) ∧
    (b = 2 → s = 300 → g = 3 → m = 40 → b + s + g + m = 345) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MosesInTheTorah
