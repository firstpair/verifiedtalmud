import VerifiedTalmud.Catalog
/-! 91b:18. Without guarantee. With guarantee. -/
namespace Talmud.ReuvenResoldWithGuarantee
open Catalog

def words : List String := ["אמר", "רמי", "בר", "חמא", "ראובן", "שמכר", "שדה", "לשמעון", "שלא", "באחריות", "ואתא", "שמעון", "ומכרה", "לראובן", "באחריות"]

abbrev guarantee5106 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 0).take 4 = ["אמר", "רמי", "בר", "חמא"]) else
  false

theorem textualCase  :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 4).take 6 = ["ראובן", "שמכר", "שדה", "לשמעון", "שלא", "באחריות"]) ∧
    (guarantee5106 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 12).take 3 = ["ומכרה", "לראובן", "באחריות"]) ∧
    (guarantee5106 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReuvenResoldWithGuarantee
