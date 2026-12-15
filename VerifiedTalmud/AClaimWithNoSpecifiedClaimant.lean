import VerifiedTalmud.Catalog
/-! 39a:1–2. Assume two distinct eligible recipients. For any given claimant the debtor can point to a different recipient, as in Rav Mari’s objection. Restrict eligibility to one named claimant. This tests the availability of the evasion alone. -/
namespace Talmud.AClaimWithNoSpecifiedClaimant
open Catalog

def paragraph1 : List String := ["שלא", "יהא", "חוטא", "נשכר"]
def paragraph2 : List String := ["ונתביה", "לעניים", "אמר", "רב", "מרי", "משום", "דהוי", "ממון", "שאין", "לו", "תובעים:"]

def words : List String := paragraph1 ++ paragraph2
abbrev canRedirect (eligible : Nat → Prop) (claimant : Nat) := ∃ other, eligible other ∧ other ≠ claimant

def inPassage (p : Person) : Bool :=
  if p = «rav-mari-b-rachel» then decide ((words.drop 6).take 3 = ["אמר", "רב", "מרי"]) else
  false

theorem textualCase (E : Nat → Prop) (a b c : Nat) :
    (inPassage «rav-mari-b-rachel» = true ∧
     (words.drop 0).take 4 = ["שלא", "יהא", "חוטא", "נשכר"] ∧
     (words.drop 4).take 2 = ["ונתביה", "לעניים"] ∧
     (words.drop 11).take 4 = ["ממון", "שאין", "לו", "תובעים:"]) ∧
    (a ≠ b → E a → E b → canRedirect E c) := by
  refine ⟨by decide, ?_⟩
  intro hab ha hb; by_cases h : a = c
  · exact ⟨b, hb, fun e => hab (h.trans e.symm)⟩
  · exact ⟨a, ha, h⟩

theorem consequence (c : Nat) :
    (inPassage «rav-mari-b-rachel» = true ∧
     (words.drop 6).take 9 = ["אמר", "רב", "מרי", "משום", "דהוי", "ממון", "שאין", "לו", "תובעים:"]) ∧
    (¬ canRedirect (fun x => x = c) c) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨x, h, ne⟩; exact ne h

end Talmud.AClaimWithNoSpecifiedClaimant
