import VerifiedTalmud.Catalog
/-! 43a:14. Measure the whole in two equal positive shares. Compare taking one out of two available shares with taking the entire one available share. This checks the distinction raised against the analogy. When the act cannot exceed the available portion, no remainder identifies that portion exactly. It need not coincide with the whole. -/
namespace Talmud.HisdaAndThePortionLeftOver
open Catalog

def words : List String := ["דרש", "רבה", "בר", "רב", "הונא", "כשם", "שהמקדש", "חצי", "אשה", "אינה", "מקודשת", "כך", "חציה", "שפחה", "וחציה", "בת", "חורין", "שנתקדשה", "אינה", "מקודשת", "א\"ל", "רב", "חסדא", "מי", "דמי", "התם", "שייר", "בקנינו", "הכא", "לא", "שייר", "בקנינו"]

def remainder (capacity taken : Nat) := capacity - taken

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 21).take 2 = ["רב", "חסדא"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 1).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  false

theorem textualCase (h : Nat) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 6).take 3 = ["שהמקדש", "חצי", "אשה"] ∧
     (words.drop 25).take 3 = ["התם", "שייר", "בקנינו"] ∧
     (words.drop 28).take 4 = ["הכא", "לא", "שייר", "בקנינו"]) ∧
    (remainder (h+h) h ≠ remainder h h ↔ 0 < h) := by
  refine ⟨by decide, ?_⟩
  unfold remainder
  omega

theorem consequence (taken capacity whole : Nat) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 12).take 5 = ["חציה", "שפחה", "וחציה", "בת", "חורין"] ∧
     (words.drop 23).take 2 = ["מי", "דמי"] ∧
     (words.drop 28).take 4 = ["הכא", "לא", "שייר", "בקנינו"]) ∧
    (taken ≤ capacity → capacity ≤ whole → (remainder capacity taken = 0 ∧ taken < whole ↔ taken = capacity ∧ capacity < whole)) := by
  refine ⟨by decide, ?_⟩
  unfold remainder
  omega

end Talmud.HisdaAndThePortionLeftOver
