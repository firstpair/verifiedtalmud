import VerifiedTalmud.Catalog
/-! 47a:1–2. The continuation includes comparably manifest falsehoods. A Torah disqualification suffices regardless of a second ground. A rabbinic disqualification changes the result precisely when the Torah ground was absent. -/
namespace Talmud.TwoSourcesOfOathDisqualification
open Catalog

def paragraph1 : List String := ["וכל", "דדמי", "ליה:"]
def paragraph2 : List String := ["היה", "אחד", "מהן", "משחק", "בקוביא:", "הא", "תו", "למה", "לי", "תנא", "פסולא", "דאוריית'", "וקתני", "פסולא", "דרבנן:"]

def words : List String := paragraph1 ++ paragraph2
abbrev excluded275 (torah rabbinic : Bool) := torah || rabbinic

theorem textualCase (r : Bool) :
    ((words.drop 0).take 3 = ["וכל", "דדמי", "ליה:"] ∧
     (words.drop 12).take 3 = ["תנא", "פסולא", "דאוריית'"]) ∧
    (excluded275 true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (t : Bool) :
    ((words.drop 3).take 5 = ["היה", "אחד", "מהן", "משחק", "בקוביא:"] ∧
     (words.drop 15).take 3 = ["וקתני", "פסולא", "דרבנן:"]) ∧
    (excluded275 t true ≠ excluded275 t false ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TwoSourcesOfOathDisqualification
