import VerifiedTalmud.Catalog
/-! 72b:18. Represent positions by numbers. Each stitched position must have been marked in the design. Take the union of the two sets of stitched positions. No assumption requires every mark to have been stitched yet. -/
namespace Talmud.EmbroideryOnTheMarkedDesign
open Catalog

def words : List String := ["(שמות", "כו,", "לו)", "מעשה", "רוקם", "(שמות", "כו,", "א)", "מעשה", "חושב", "אמר", "רבי", "אלעזר", "שרוקמין", "במקום", "שחושבין"]

abbrev followsDesign (marked stitched : Nat → Prop) := ∀ x, stitched x → marked x

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 10).take 3 = ["אמר", "רבי", "אלעזר"]) else
  false

theorem textualCase (m s : Nat → Prop) (x : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 3).take 2 = ["מעשה", "רוקם"] ∧
     (words.drop 8).take 2 = ["מעשה", "חושב"] ∧
     (words.drop 13).take 3 = ["שרוקמין", "במקום", "שחושבין"]) ∧
    (followsDesign m s → s x → m x) := by
  refine ⟨by decide, ?_⟩
  intro h hs; exact h x hs

theorem consequence (m s t : Nat → Prop) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 13).take 3 = ["שרוקמין", "במקום", "שחושבין"]) ∧
    (followsDesign m (fun x => s x ∨ t x) ↔ followsDesign m s ∧ followsDesign m t) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h; exact ⟨fun x hs => h x (.inl hs), fun x ht => h x (.inr ht)⟩
  · rintro ⟨hs, ht⟩ x h; exact h.elim (hs x) (ht x)

end Talmud.EmbroideryOnTheMarkedDesign
