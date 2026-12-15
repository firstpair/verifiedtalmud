import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 42a:11–12. Under an exclusive reading the child label and the forbidden-relations label never coincide. Compare the ordinary case with the waiting period. Allow the child’s exposure to forbidden relationships as a second route to that protective purpose. -/
namespace Talmud.ProtectionOfTheChildAndItsPurpose
open Catalog

def paragraph11 : List String := ["מתיב", "רב", "חנניה", "בכולן", "אני", "קורא", "בהן", "משום", "תקנת", "ערוה", "וכאן", "משום", "תקנת", "ולד", "ואם", "איתא", "כולהו", "משום", "תקנת", "ערוה"]
def paragraph12 : List String := ["האי", "משום", "תקנת", "ולד", "דלא", "לפגע", "בהו", "ערוה"]

def words : List String := paragraph11 ++ paragraph12
abbrev distinctLabels (child : Bool) := (child,!child)
abbrev prevents (ordinary childRisk : Bool) := ordinary || childRisk

def inPassage (p : Person) : Bool :=
  if p = «rav-hananya» then decide ((words.drop 1).take 2 = ["רב", "חנניה"]) else
  false

theorem textualCase  :
    (inPassage «rav-hananya» = true ∧
     (words.drop 0).take 3 = ["מתיב", "רב", "חנניה"] ∧
     (words.drop 3).take 11 = ["בכולן", "אני", "קורא", "בהן", "משום", "תקנת", "ערוה", "וכאן", "משום", "תקנת", "ולד"]) ∧
    (distinctLabels true ≠ distinctLabels false ∧ (distinctLabels true).2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rav-hananya» = true ∧
     (words.drop 20).take 8 = ["האי", "משום", "תקנת", "ולד", "דלא", "לפגע", "בהו", "ערוה"]) ∧
    (prevents (!c) c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ProtectionOfTheChildAndItsPurpose
