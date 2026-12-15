import VerifiedTalmud.Catalog
/-! 18a:17. The translation identifies Adam as the subject. Ami assigns last to creation and first to punishment. A single ordering parameter always yields the same endpoint. Distinct endpoints require distinct contexts. -/
namespace Talmud.AmisTwoOrdersForAdam
open Catalog

def words : List String := ["כדר'", "אמי", "דא\"ר", "אמי", "אחור", "למעשה", "בראשית", "וקדם", "לפורענות"]

inductive Position where | first | last deriving DecidableEq
abbrev rankIn (punishment : Bool) := if punishment then Position.first else Position.last

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 1).take 1 = ["אמי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 4).take 5 = ["אחור", "למעשה", "בראשית", "וקדם", "לפורענות"]) ∧
    (rankIn false = .last ∧ rankIn true = .first) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 4).take 5 = ["אחור", "למעשה", "בראשית", "וקדם", "לפורענות"]) ∧
    (rankIn a ≠ rankIn b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AmisTwoOrdersForAdam
