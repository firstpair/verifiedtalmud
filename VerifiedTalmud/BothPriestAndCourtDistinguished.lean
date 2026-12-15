import VerifiedTalmud.Catalog
/-! 7b:1. The first flag marks that the anointed priest was a distinguished scholar, the second that the judges were. Rav Pappa requires both. “Both of them” are the anointed priest and the court: two parties. -/
namespace Talmud.BothPriestAndCourtDistinguished
open Catalog

def words : List String := ["אמר", "רב", "פפא", "כגון", "שהיו", "מופלין", "שניהן"]

abbrev separateRulings (priestExpert courtExpert : Bool) : Bool := priestExpert && courtExpert
abbrev expertsRequired : Nat := 2

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 4 = ["אמר", "רב", "פפא", "כגון"]) ∧
    (separateRulings true c = c ∧ separateRulings false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (n : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 5).take 2 = ["מופלין", "שניהן"]) ∧
    (n = expertsRequired → n = 2) := by
  refine ⟨by decide, ?_⟩
  intro e
  subst e
  rfl

end Talmud.BothPriestAndCourtDistinguished
