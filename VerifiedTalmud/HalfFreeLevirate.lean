import VerifiedTalmud.Catalog
/-! 43a:18. Measure status in two equal halves. Reuben, Simeon and Levi are the customary names for three brothers. -/
namespace Talmud.HalfFreeLevirate
open Catalog

def words : List String := ["אמר", "רב", "חסדא", "חציה", "שפחה", "וחציה", "בת", "חורין", "שנתקדשה", "לראובן", "ונשתחררה", "וחזרה", "ונתקדשה", "לשמעון", "ומתו", "שניהם", "מתייבמת", "ללוי"]

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 2).take 1 = ["חסדא"]) else
  false

theorem textualCase (h f : Nat) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 3).take 5 = ["חציה", "שפחה", "וחציה", "בת", "חורין"]) ∧
    (h + f = 2 → h = 1 → f = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (b d : Nat) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 8).take 10 = ["שנתקדשה", "לראובן", "ונשתחררה", "וחזרה", "ונתקדשה", "לשמעון", "ומתו", "שניהם", "מתייבמת", "ללוי"]) ∧
    (b = 3 → d = 2 → b - d = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.HalfFreeLevirate
