import VerifiedTalmud.Catalog
/-! 17a:8–9. Use the aligned reading’s benchmark of bowing plus ordinary departure by the shortest route. Actual service and exit must fit strictly below it. Use discrete time and hold the fast exit fixed. This models Rabbi Zeira’s conditional example, leaving the measure itself open. -/
namespace Talmud.ZeirasShortestExitBudget
open Catalog

def paragraph8 : List String := ["מתקיף", "לה", "ר'", "זירא", "אלא", "דקיימא", "לן", "טמא", "ששימש", "במיתה", "היכי", "משכחת", "לה", "אי", "דלא", "שהה", "היכי", "עביד", "עבודה", "אי", "דשהה", "בר", "כרת", "הוא"]
def paragraph9 : List String := ["אי", "אמרת", "בשלמא", "שיעורא", "גמירי", "משכחת", "לה", "דאניס", "נפשיה", "בקצרה", "ועבד", "עבודה"]

def words : List String := paragraph8 ++ paragraph9
abbrev below (service exitTime bow ordinary : Nat) := service + exitTime < bow + ordinary

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 2).take 2 = ["ר'", "זירא"]) else
  false

theorem textualCase (s e b o : Nat) :
    (inPassage «rav-zera» = true ∧
     (words.drop 13).take 6 = ["אי", "דלא", "שהה", "היכי", "עביד", "עבודה"] ∧
     (words.drop 31).take 5 = ["דאניס", "נפשיה", "בקצרה", "ועבד", "עבודה"]) ∧
    (below s e b o ↔ s < b + o - e) := by
  refine ⟨by decide, ?_⟩
  unfold below
  omega

theorem consequence (e b o : Nat) :
    (inPassage «rav-zera» = true ∧
     (words.drop 27).take 4 = ["שיעורא", "גמירי", "משכחת", "לה"] ∧
     (words.drop 33).take 3 = ["בקצרה", "ועבד", "עבודה"]) ∧
    ((∃ s, 0 < s ∧ below s e b o) ↔ e + 1 < b + o) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨s,hs,h⟩
    unfold below at h
    omega
  · intro h
    exact ⟨1, by decide, by unfold below; omega⟩

end Talmud.ZeirasShortestExitBudget
