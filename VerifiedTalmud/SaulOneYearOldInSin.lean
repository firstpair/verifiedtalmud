import VerifiedTalmud.Catalog
/-! 22b:17. Rav Huna reads “Saul was one year old when he began to reign” as like a one-year-old, who has not tasted sin. A child beyond his first year has begun to sin, so Rav Huna’s comparison requires the one-year-old. -/
namespace Talmud.SaulOneYearOldInSin
open Catalog

def words : List String := ["(שמואל", "א", "יג,", "א)", "בן", "שנה", "שאול", "במלכו", "אמר", "רב", "הונא", "כב", "שנה", "שלא", "טעם", "טעם", "חטא"]

abbrev sinless (yearsOfLife : Nat) : Bool := decide (yearsOfLife ≤ 1)

def inPassage (p : Person) : Bool :=
  if p = «king-saul» then decide ((words.drop 6).take 2 = ["שאול", "במלכו"]) else
  if p = «rav-huna» then decide ((words.drop 8).take 3 = ["אמר", "רב", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «king-saul» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 4).take 4 = ["בן", "שנה", "שאול", "במלכו"]) ∧
    (sinless 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «king-saul» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 13).take 4 = ["שלא", "טעם", "טעם", "חטא"]) ∧
    (sinless 2 = false ∧ sinless 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SaulOneYearOldInSin
