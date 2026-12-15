import VerifiedTalmud.Catalog
/-! 132a:8–11. Fix covenant for the adult example and vary any evidence about generations. This tests the proposed inference only. Use only the cited term for each counterexample. The first row represents adult circumcision and the second fringes. -/
namespace Talmud.TwoOverinclusiveSabbathAnalogies
open Catalog

def paragraph8 : List String := ["אלא", "אתיא", "ברית", "ברית"]
def paragraph9 : List String := ["גדול", "דכתיב", "ביה", "ברית", "לידחי", "שבת"]
def paragraph10 : List String := ["אלא", "אתיא", "דורות", "דורות"]
def paragraph11 : List String := ["ציצית", "דכתיב", "ביה", "דורות", "לידחי", "שבת"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
abbrev inferred (covenant generations useCovenant : Bool) := if useCovenant then covenant else generations

theorem textualCase (g : Bool) :
    ((words.drop 1).take 3 = ["אתיא", "ברית", "ברית"] ∧
     (words.drop 4).take 6 = ["גדול", "דכתיב", "ביה", "ברית", "לידחי", "שבת"]) ∧
    (inferred true g true = inferred true true true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (c : Bool) :
    ((words.drop 11).take 3 = ["אתיא", "דורות", "דורות"] ∧
     (words.drop 14).take 6 = ["ציצית", "דכתיב", "ביה", "דורות", "לידחי", "שבת"]) ∧
    ((inferred true false c || inferred false true c) = true ∧ inferred true false c ≠ inferred false true c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TwoOverinclusiveSabbathAnalogies
