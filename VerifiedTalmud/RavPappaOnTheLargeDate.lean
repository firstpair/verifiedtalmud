import VerifiedTalmud.Catalog
/-! 78b:12. The first flag marks food the size of a large date, the second eating on Yom Kippur; one is liable when both hold. Rav Pappa asks the question; anyone the model marks as asking is Rav Pappa. -/
namespace Talmud.RavPappaOnTheLargeDate
open Catalog

def words : List String := ["האוכל", "ככותבת", "הגסה", "בעי", "רב", "פפא"]

abbrev liableForEating (atLeastLargeDate onYomKippur : Bool) : Bool := atLeastLargeDate && onYomKippur
abbrev asker (p : Person) : Bool := decide (p = «rav-pappa»)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 4).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 3 = ["האוכל", "ככותבת", "הגסה"]) ∧
    (liableForEating true y = y) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 3).take 3 = ["בעי", "רב", "פפא"]) ∧
    (∀ p : Person, asker p = true → p = «rav-pappa») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.RavPappaOnTheLargeDate
