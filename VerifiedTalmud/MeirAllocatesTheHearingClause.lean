import VerifiedTalmud.Catalog
/-! 5a:1. Track availability of a textual basis. Rabbi Meir assigns shall hear and fear to proclamation, freeing the other clause. Assume each textual basis is assigned to just one use. The other clause is the prohibition discussed across the page boundary. -/
namespace Talmud.MeirAllocatesTheHearingClause
open Catalog

def words : List String := ["להכרזה", "ורבי", "מאיר", "הכרזה", "מישמעו", "ויראו", "נפקא:"]

abbrev supplies (hearing other : Bool) := hearing || other
abbrev distinctUses (hearing other : Bool) := hearing && other

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 1).take 2 = ["ורבי", "מאיר"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 1).take 6 = ["ורבי", "מאיר", "הכרזה", "מישמעו", "ויראו", "נפקא:"]) ∧
    (supplies true o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (h o : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 1 = ["להכרזה"] ∧
     (words.drop 3).take 4 = ["הכרזה", "מישמעו", "ויראו", "נפקא:"]) ∧
    ((supplies h o = true ∧ distinctUses h o = false) ↔ h ≠ o) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases o <;> decide

end Talmud.MeirAllocatesTheHearingClause
