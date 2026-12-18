import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 20b:4–5. EXCEPTION Selecting white hairs among dark ones removes the ordinary difference in minimum counts. -/
namespace Talmud.SabbathHairCount
open Catalog

def liable (p : Option Person) (selecting : Bool) (n : Nat) :=
  (if p = some «rabbi-eliezer-b-hyrcanus» ∨ selecting = true then 1 else 2) ≤ n

def attribution4 : List String := ["תנא", "הנוטל", "מלא", "פי", "הזוג", "בשבת", "חייב", "וכמה", "מלא", "פי", "הזוג", "אמר", "רב", "יהודה", "שתים", "והתניא", "לקרחה", "שתים", "אימא", "וכן", "לקרחה", "שתים"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution4.drop 11).take 4 = ["אמר", "רב", "יהודה", "שתים"]) else
  false

theorem contrast (s : Bool) (n : Nat) :
    (participant «rav-yehudah-b-yechezkel» = true) ∧
    ((liable (some «rabbi-eliezer-b-hyrcanus») s n ∧ ¬ liable none s n) ↔ s = false ∧ n = 1) := by
  refine ⟨by decide, ?_⟩
  cases s <;> simp [liable] <;> omega

theorem selection (n : Nat) : liable none true n ↔ liable (some «rabbi-eliezer-b-hyrcanus») false n := by
  simp [liable]

end Talmud.SabbathHairCount
