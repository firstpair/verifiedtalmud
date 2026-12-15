import VerifiedTalmud.Catalog
/-! 43a:3. Distinguish the animal burnt offering from the two bird offerings and the burned bulls and goats. Count flesh separately from sacrificial portions. Record the stated hide and flesh grants. None means no such grant is listed in this clause. -/
namespace Talmud.WhatBloodPermitsForEachOffering
open Catalog

def words : List String := ["העולה", "דמה", "מתיר", "את", "בשרה", "למזבח", "ועורה", "לכהנים", "עולת", "העוף", "דמה", "מתיר", "את", "בשרה", "למזבח", "חטאת", "העוף", "דמה", "מתיר", "את", "בשרה", "לכהנים", "פרים", "הנשרפים", "ושעירים", "הנשרפים", "דמן", "מתיר", "את", "אימוריהן", "ליקרב"]

inductive Offering where | animal | birdBurnt | birdSin | burned deriving DecidableEq
abbrev fleshToAltar (o : Offering) := o == .animal || o == .birdBurnt
abbrev priests (o : Offering) : Option String := match o with
  | .animal => some "hide"
  | .birdSin => some "flesh"
  | _ => none

theorem textualCase (o : Offering) :
    ((words.drop 0).take 8 = ["העולה", "דמה", "מתיר", "את", "בשרה", "למזבח", "ועורה", "לכהנים"] ∧
     (words.drop 8).take 7 = ["עולת", "העוף", "דמה", "מתיר", "את", "בשרה", "למזבח"]) ∧
    (fleshToAltar o = true ↔ o = .animal ∨ o = .birdBurnt) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Offering) :
    ((words.drop 15).take 7 = ["חטאת", "העוף", "דמה", "מתיר", "את", "בשרה", "לכהנים"] ∧
     (words.drop 22).take 9 = ["פרים", "הנשרפים", "ושעירים", "הנשרפים", "דמן", "מתיר", "את", "אימוריהן", "ליקרב"]) ∧
    ((priests o).isSome = true ↔ o = .animal ∨ o = .birdSin) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.WhatBloodPermitsForEachOffering
