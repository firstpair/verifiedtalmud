import VerifiedTalmud.Catalog
/-! 16a:7. The first component records disclosure to Joshua. The answer rules that out independently of the response to the crowd. The second component records occupying the people with a campaign. This addresses their pressure on Joshua while leaving the lost teachings undisclosed. -/
namespace Talmud.WhatJoshuaCouldNotRecover
open Catalog

def words : List String := ["אמר", "לו", "הקב\"ה", "לומר", "לך", "אי", "אפשר", "לך", "וטורדן", "במלחמה", "שנאמר", "(יהושע", "א,", "א)", "ויהי", "אחרי", "מות", "משה", "עבד", "ה'", "ויאמר", "ה'", "וגו'"]

abbrev response197 (distraction : Bool) := (false, distraction)

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 17).take 1 = ["משה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 3).take 4 = ["לומר", "לך", "אי", "אפשר"]) ∧
    ((response197 d).1 = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «moses» = true ∧
     (words.drop 7).take 3 = ["לך", "וטורדן", "במלחמה"] ∧
     (words.drop 14).take 4 = ["ויהי", "אחרי", "מות", "משה"]) ∧
    (response197 true = (false,true)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhatJoshuaCouldNotRecover
