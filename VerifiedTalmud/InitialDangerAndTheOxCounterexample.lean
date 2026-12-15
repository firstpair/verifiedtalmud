import VerifiedTalmud.Catalog
/-! 6b:6–8. The discussion turns from Shmuel’s pit classification to a fallen tree or wall that began harmlessly. Count Pit and Ox as established examples of liability. Leave the derivation for the fallen object pending. -/
namespace Talmud.InitialDangerAndTheOxCounterexample
open Catalog

def paragraph6 : List String := ["אי", "דלא", "אפקרינהו", "לשמואל", "דאמר", "כולם", "מבורו", "למדנו", "היינו", "בור"]
def paragraph7 : List String := ["לעולם", "דאפקרינהו", "ולא", "דמי", "לבור", "מה", "לבור", "שכן", "תחילת", "עשייתו", "לנזק", "תאמר", "בהני", "שאין", "תחילת", "עשייתן", "לנזק"]
def paragraph8 : List String := ["שור", "יוכיח"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev teacher := «shmuel-(amora)»
inductive Case where | pit | fallen | ox deriving DecidableEq
abbrev hazardousInitially (c : Case) := c == .pit
abbrev established (c : Case) := c != .fallen

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 1 = ["לשמואל"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 3).take 5 = ["לשמואל", "דאמר", "כולם", "מבורו", "למדנו"] ∧
     (words.drop 15).take 6 = ["מה", "לבור", "שכן", "תחילת", "עשייתו", "לנזק"]) ∧
    (teacher = «shmuel-(amora)» ∧ hazardousInitially .pit ≠ hazardousInitially .fallen) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Case) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 23).take 4 = ["שאין", "תחילת", "עשייתן", "לנזק"] ∧
     (words.drop 27).take 2 = ["שור", "יוכיח"]) ∧
    ((established c = true ∧ hazardousInitially c = false) ↔ c = .ox) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.InitialDangerAndTheOxCounterexample
