import VerifiedTalmud.Catalog
/-! 55b:1–2. The first flag marks a spring higher than the river, the second that the water seeps up through the ground. Rav Mesharshiya answers that such springs are ladders of the Euphrates: the water rises to them. Genesis 2:14 names it the fourth river: after the three named before it, one river of the four remains. -/
namespace Talmud.LaddersOfTheEuphrates
open Catalog

def paragraph1 : List String := ["עינתא", "דמידליין", "אמר", "רב", "משרשיא", "הנהו", "סולמי", "דפרת", "נינהו"]
def paragraph2 : List String := ["והא", "כתיב", "(בראשית", "ב,", "יד)", "והנהר", "הרביעי", "הוא", "פרת"]

def words : List String := paragraph1 ++ paragraph2
abbrev fromEuphrates (springHigher seepsUpward : Bool) : Bool := !springHigher || seepsUpward
abbrev remainingRivers (total named : Nat) : Nat := total - named

def inPassage (p : Person) : Bool :=
  if p = «rav-mesharshiya» then decide ((words.drop 3).take 2 = ["רב", "משרשיא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-mesharshiya» = true ∧
     (words.drop 5).take 4 = ["הנהו", "סולמי", "דפרת", "נינהו"]) ∧
    (fromEuphrates true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (n : Nat) :
    (inPassage «rav-mesharshiya» = true ∧
     (words.drop 14).take 4 = ["והנהר", "הרביעי", "הוא", "פרת"]) ∧
    (n = 3 → remainingRivers 4 n = 1) := by
  refine ⟨by decide, ?_⟩
  unfold remainingRivers
  omega

end Talmud.LaddersOfTheEuphrates
