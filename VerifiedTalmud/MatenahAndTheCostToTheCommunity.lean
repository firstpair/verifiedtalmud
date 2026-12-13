import VerifiedTalmud.Catalog
/-! 48a:11–12. In the corrected formulation of Rav Matena’s report a man cannot shift his own burial expense to the community to benefit his heirs. If the estate first pays what it can, making the community pay everything would save the heirs exactly the community’s extra expense. Under the same convention the extra cost to the public is positive precisely when both the estate and the expense are positive. It cannot exceed either quantity. -/
namespace Talmud.MatenahAndTheCostToTheCommunity
open Catalog

def paragraph11 : List String := ["אמר", "רב", "מתנה", "האומר", "אם", "מתה", "לא", "תקברוה", "מנכסיו", "שומעין", "לו", "מ\"ש", "כי", "אמר", "דנפלי", "נכסי", "קמי", "יתמי", "כי", "לא", "אמר", "נמי", "נכסי", "קמי", "יתמי", "רמו"]
def paragraph12 : List String := ["אלא", "האומר", "אם", "מת", "הוא", "לא", "תקברוהו", "מנכסיו", "אין", "שומעין", "לו", "לאו", "כל", "הימנו", "שיעשיר", "את", "בניו", "ויפיל", "עצמו", "על", "הציבור:"]

def words : List String := paragraph11 ++ paragraph12
def estateShare (assets cost : Nat) := min assets cost
def publicShare (assets cost : Nat) := cost - estateShare assets cost

def inPassage (p : Person) : Bool :=
  if p = «rav-matenah» then decide ((words.drop 1).take 2 = ["רב", "מתנה"]) else
  false

theorem textualCase (a c : Nat) :
    (inPassage «rav-matenah» = true ∧
     (words.drop 28).take 9 = ["אם", "מת", "הוא", "לא", "תקברוהו", "מנכסיו", "אין", "שומעין", "לו"] ∧
     (words.drop 40).take 7 = ["שיעשיר", "את", "בניו", "ויפיל", "עצמו", "על", "הציבור:"]) ∧
    (a - (a-c) = c - publicShare a c) := by
  refine ⟨by decide, ?_⟩
  unfold publicShare estateShare
  omega

theorem consequence (a c : Nat) :
    (inPassage «rav-matenah» = true ∧
     (words.drop 37).take 6 = ["לאו", "כל", "הימנו", "שיעשיר", "את", "בניו"] ∧
     (words.drop 43).take 4 = ["ויפיל", "עצמו", "על", "הציבור:"]) ∧
    ((publicShare a c < c ↔ 0 < a ∧ 0 < c) ∧ c - publicShare a c ≤ a) := by
  refine ⟨by decide, ?_⟩
  unfold publicShare estateShare
  omega

end Talmud.MatenahAndTheCostToTheCommunity
