import VerifiedTalmud.Catalog
/-! 91b:24. The first flag marks that Rava asked, the second that Rav Pappa and his fellows were tested. Rav Pappa reports that Rava tested them. Two: Rav Pappa, who reports, and Rava, who tested them; each named party counts one. -/
namespace Talmud.RavaTestedRavPappa
open Catalog

def words : List String := ["אמר", "רב", "פפא", "בדיק", "לן", "רבא"]

abbrev tested (teacher students : Bool) : Bool := teacher && students
abbrev named (reporter tester : Bool) : Nat := (if reporter then 1 else 0) + (if tester then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 2 = ["רב", "פפא"]) else
  if p = «rava» then decide ((words.drop 5).take 1 = ["רבא"]) else
  false

theorem textualCase (t s : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 3).take 3 = ["בדיק", "לן", "רבא"]) ∧
    (tested t s = true ↔ t = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 6 = ["אמר", "רב", "פפא", "בדיק", "לן", "רבא"]) ∧
    (named true true = 2 ∧ named false true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavaTestedRavPappa
