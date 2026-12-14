import VerifiedTalmud.Catalog
/-! 10b:13. Number the seven comparative terms from zero. A true flag marks a term said with the comparative prefix. Reading his exclusion as the bare form follows the wording of his statement. -/
namespace Talmud.JerusalemWithoutComparison
open Catalog

def words : List String := ["כאימרא", "כדירים", "כעצים", "כאשים", "כמזבח", "כהיכל", "כירושלים", "נדר", "באחד", "מכל", "משמשי", "המזבח", "אף", "על", "פי", "שלא", "הזכיר", "קרבן", "הרי", "זה", "נדר", "בקרבן", "רבי", "יהודה", "אומר", "האומר", "ירושלים", "לא", "אמר", "כלום"]

abbrev binds (comparative : Bool) := comparative

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 23).take 1 = ["יהודה"]) else
  false

theorem textualCase (n i : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 7 = ["כאימרא", "כדירים", "כעצים", "כאשים", "כמזבח", "כהיכל", "כירושלים"]) ∧
    (n = 7 → i < n → i ≤ 6) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (k : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 25).take 5 = ["האומר", "ירושלים", "לא", "אמר", "כלום"]) ∧
    (binds k = false ↔ k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.JerusalemWithoutComparison
