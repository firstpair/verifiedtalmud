import VerifiedTalmud.Catalog
/-! 43b:1. One who sacrifices his inclination. He honors me. -/
namespace Talmud.SacrificingTheInclination
open Catalog

def words : List String := ["אריב\"ל", "כל", "הזובח", "את", "יצרו", "ומתודה", "עליו", "מעלה", "עליו", "הכתוב", "כאילו", "כיבדו", "להקב\"ה", "בשני", "עולמים", "העולם", "הזה", "והעולם", "הבא", "דכתיב", "(תהלים", "נ,", "כג)", "זובח", "תודה", "יכבדנני"]

abbrev honored3846 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 0).take 1 = ["אריב\"ל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 1).take 6 = ["כל", "הזובח", "את", "יצרו", "ומתודה", "עליו"]) ∧
    (honored3846 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 23).take 3 = ["זובח", "תודה", "יכבדנני"]) ∧
    (honored3846 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SacrificingTheInclination
