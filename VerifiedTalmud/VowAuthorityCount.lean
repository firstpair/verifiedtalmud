import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 29b:12-14. The three opinions differ on annulment by one or two possible levirs.
MODEL: Compare stated outcomes before the special explanation involving maamar. Do not assume a common mechanism.
-/
namespace Talmud.VowAuthorityCount
open Catalog

def test (v : Person) (n : Nat) := 1≤n ∧ n≤2 ∧ (v=«rabbi-eliezer-b-hyrcanus» ∨ (v=«rabbi-yehoshua-b-hananyah» ∧ n=1))

def attribution14 : List String := ["וא\"ר", "אמי", "(בר", "אהבה)", "הכא", "במאי", "עסקינן", "כגון", "דעבד", "בה", "מאמר", "וב\"ש", "היא", "דאמר", "מאמר", "קונה", "קנין", "גמור"]

def participant (p : Person) : Bool :=
  if p = «ami-bar-ahava» then decide ((attribution14.drop 1).take 3 = ["אמי", "(בר", "אהבה)"]) else
  false

theorem firstPair (n : Nat) :
    (participant «ami-bar-ahava» = true) ∧
    (test «rabbi-eliezer-b-hyrcanus» n ∧ ¬test «rabbi-yehoshua-b-hananyah» n ↔ n=2) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»]; omega

theorem secondPair (n : Nat) :
    (participant «ami-bar-ahava» = true) ∧
    (test «rabbi-yehoshua-b-hananyah» n ∧ ¬test «rabbi-akiva» n ↔ n=1) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»,«rabbi-akiva»] at * <;> omega

end Talmud.VowAuthorityCount
