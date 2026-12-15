import VerifiedTalmud.Catalog
/-! 43a:19–20. The first flag marks that the sources have a stringency, here greater sanctity, the second that the target shares it. The firstborn’s sanctity applies even to unconsecrated animals and is not greater in that way, so the derivation fails. The flags mark a firstborn, a priest and an animal consecrated by its owner. Priests and firstborns are holy of themselves; a consecrated animal is not, so it cannot be derived from them, and all three verses are needed. -/
namespace Talmud.ThreeVersesOnBlemishesAreNeeded
open Catalog

def paragraph19 : List String := ["חדא", "מחדא", "לא", "אתיא", "תיתי", "חדא", "מתרתי", "מהי", "תיתי", "לא", "לכתב", "רחמנא", "בבכור", "ותיתי", "מהנך", "מה", "להנך", "שכן", "קדושתן", "מרובה", "ונוהגין", "בפשוטין"]
def paragraph20 : List String := ["בקדשים", "ותיתי", "מהנך", "מה", "להנך", "שכן", "קדושתן", "מאליהן"]

def words : List String := paragraph19 ++ paragraph20
abbrev learnable (othersHaveExtra targetShares : Bool) : Bool := !othersHaveExtra || targetShares
abbrev selfSanctified (firstborn priest consecrated : Bool) : Bool := (firstborn || priest) && !consecrated

theorem textualCase (t : Bool) :
    ((words.drop 15).take 5 = ["מה", "להנך", "שכן", "קדושתן", "מרובה"]) ∧
    (learnable true t = t ∧ learnable false t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (f p : Bool) :
    ((words.drop 27).take 3 = ["שכן", "קדושתן", "מאליהן"]) ∧
    (selfSanctified f p true = false ∧ selfSanctified true false false = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases p <;> decide

end Talmud.ThreeVersesOnBlemishesAreNeeded
