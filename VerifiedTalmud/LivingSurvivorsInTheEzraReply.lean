import VerifiedTalmud.Catalog
/-! 6a:8. The proposed extension from living participants to the dead requires both groups to be represented. Take the citation as evidence of a positive number of survivors. This establishes applicability of the comparison alone. -/
namespace Talmud.LivingSurvivorsInTheEzraReply
open Catalog

def words : List String := ["מי", "דמי", "התם", "כולהו", "איתינון", "מגו", "דמכפרה", "אחיים", "מכפרה", "נמי", "אמתים", "אלא", "הכא", "מי", "הוו", "חיים", "אין", "הכי", "נמי", "דכתיב", "(עזרא", "ג,", "יב)", "ורבים", "מהכהנים", "והלוים", "וראשי", "האבות", "וגו'"]

abbrev premise58 (living dead : Nat) := 0 < living ∧ 0 < dead
abbrev witnesses58 (elders others : Nat) := elders + others

def inPassage (p : Person) : Bool :=
  if p = «ezra» then decide ((words.drop 20).take 1 = ["(עזרא"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «ezra» = true ∧
     (words.drop 5).take 6 = ["מגו", "דמכפרה", "אחיים", "מכפרה", "נמי", "אמתים"]) ∧
    (¬ premise58 0 d) := by
  refine ⟨by decide, ?_⟩
  unfold premise58
  omega

theorem consequence (e o d : Nat) :
    (inPassage «ezra» = true ∧
     (words.drop 11).take 17 = ["אלא", "הכא", "מי", "הוו", "חיים", "אין", "הכי", "נמי", "דכתיב", "(עזרא", "ג,", "יב)", "ורבים", "מהכהנים", "והלוים", "וראשי", "האבות"]) ∧
    (0 < e → 0 < d → premise58 (witnesses58 e o) d) := by
  refine ⟨by decide, ?_⟩
  unfold premise58 witnesses58
  omega

end Talmud.LivingSurvivorsInTheEzraReply
