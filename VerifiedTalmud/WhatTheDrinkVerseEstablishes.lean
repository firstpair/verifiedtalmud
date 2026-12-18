import VerifiedTalmud.Catalog
import VerifiedTalmud.DetachedAndAttachedVerses
/-! 16a:11. On the proposed reading the verse establishes preparation of food for impurity. Model that conclusion as the first coordinate. Either value of the second coordinate remains possible. Use the distinction in 16a:12 between detached and attached water. Assign this clause to detached water and omit the other clause for this test. -/
namespace Talmud.WhatTheDrinkVerseEstablishes
open Catalog

def words : List String := ["ת\"ש", "(ויקרא", "יא,", "לד)", "וכל", "משקה", "אשר", "ישתה", "בכל", "כלי", "יטמא", "מאי", "יטמא", "הכשיר"]

abbrev scope1695 := Talmud.DetachedAndAttachedVerses.covers
abbrev reading1695 (prepares impure : Bool) := (prepares, impure)

theorem textualCase (i : Bool) :
    ((words.drop 11).take 3 = ["מאי", "יטמא", "הכשיר"]) ∧
    ((reading1695 true i).1 = true ∧ (reading1695 true i).2 = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (a : Bool) :
    ((words.drop 4).take 7 = ["וכל", "משקה", "אשר", "ישתה", "בכל", "כלי", "יטמא"]) ∧
    (scope1695 true false a = false ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.WhatTheDrinkVerseEstablishes
