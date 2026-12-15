import VerifiedTalmud.Catalog
/-! 38b:13. Compare Rabba’s contingent plan with a sale-only plan. Unused denotes no use specified by that plan. The alternative is using the loaves for the baker’s own obligation if they remain unsold. -/
namespace Talmud.TheMerchantsFallbackForUnsoldLoaves
open Catalog

def words : List String := ["וטעמא", "מאי", "אמר", "רבה", "כל", "לשוק", "אימלוכי", "מימלך", "אמר", "אי", "מזדבן", "מזדבן", "אי", "לא", "מזדבן", "איפוק", "בהו", "אנא:"]

inductive Outcome where | sale | ownUse | unused deriving DecidableEq
abbrev disposition (fallback sold : Bool) := if sold then Outcome.sale else if fallback then Outcome.ownUse else Outcome.unused

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 2).take 2 = ["אמר", "רבה"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 4).take 4 = ["כל", "לשוק", "אימלוכי", "מימלך"] ∧
     (words.drop 9).take 3 = ["אי", "מזדבן", "מזדבן"]) ∧
    (disposition f true = .sale) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 12).take 6 = ["אי", "לא", "מזדבן", "איפוק", "בהו", "אנא:"]) ∧
    (disposition true s ≠ disposition false s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheMerchantsFallbackForUnsoldLoaves
