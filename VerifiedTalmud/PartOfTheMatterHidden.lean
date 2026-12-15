import VerifiedTalmud.Catalog
/-! 4a:8–9. That “matter” means the whole matter, so the court would be liable even for abolishing an entire commandment; the verse therefore says “and the matter is hidden”. The flags mark upholding part of the commandment and uprooting all of it. Read it “hidden from the matter”: part of the matter, so the court is liable for nullifying part while upholding part, not for abolishing the whole. -/
namespace Talmud.PartOfTheMatterHidden
open Catalog

def paragraph8 : List String := ["אמר", "מר", "יכול", "יהו", "פטורין", "ואי", "בקיום", "מקצת", "וביטול", "מקצת", "פטורין", "ובעקירת", "כל", "הגוף", "פטורין", "במאי", "חייבין", "תנא", "הכי", "קא", "קשיא", "ליה", "אימא", "דבר", "כולה", "מילתא", "משמע", "ת\"ל", "ונעלם", "דבר"]
def paragraph9 : List String := ["מאי", "משמע", "אמר", "עולא", "קרי", "ביה", "ונעלם", "מדבר"]

def words : List String := paragraph8 ++ paragraph9
abbrev courtLiable (upholdsPart uprootsWhole : Bool) : Bool := upholdsPart && !uprootsWhole

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 32).take 2 = ["אמר", "עולא"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 24).take 3 = ["כולה", "מילתא", "משמע"]) ∧
    (courtLiable u true = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (w : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 34).take 4 = ["קרי", "ביה", "ונעלם", "מדבר"]) ∧
    (courtLiable true false = true ∧ courtLiable false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.PartOfTheMatterHidden
