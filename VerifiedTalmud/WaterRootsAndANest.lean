import VerifiedTalmud.Catalog
/-! 13b:1, 13b:10. The coordinates record permission to benefit and liability for misuse. Use the flag for which side the root reaches or whether the water has left. Both directions of crossing give the same root rule. Only the water becomes available outside. Use the nest discussed in the later-growth explanation. Both uses are restricted here, yet the whole-wood dedication differs on liability. The separate ashera instruction is outside this comparison. -/
namespace Talmud.WaterRootsAndANest
open Catalog

def paragraph1 : List String := ["מתני׳", "שרשי", "אילן", "[של]", "הדיוט", "הבאין", "בשל", "הקדש", "ושל", "הקדש", "שבאין", "בשל", "הדיוט", "לא", "נהנין", "ולא", "מועלין", "מעין", "שהוא", "יוצא", "מתוך", "השדה", "של", "הקדש", "לא", "נהנין", "ולא", "מועלין", "יצא", "חוץ", "לשדה", "נהנין", "ממנו"]
def paragraph10 : List String := ["מתני׳", "הקן", "שבראש", "האילן", "של", "הקדש", "לא", "נהנין", "ולא", "מועלין", "שבאשירה", "יתיז", "בקנה", "המקדיש", "את", "החורש", "מועלין", "בכולו", "גמ׳"]
def context14ap6 : List String := ["אלא", "בגידולין", "הבאין", "לאחר", "מכאן", "וקסבר", "אין", "מועלין", "בגידולין"]
def words : List String := paragraph1 ++ paragraph10

inductive ObjectKind where
  | root | spring | nest | wood
  deriving DecidableEq
def rule (kind : ObjectKind) (beyond : Bool) : Bool × Bool :=
  match kind with
  | .spring => (beyond,false)
  | .wood => (false,true)
  | _ => (false,false)

theorem boundary (b : Bool) :
    ((words.drop 5).take 12 = ["הבאין", "בשל", "הקדש", "ושל", "הקדש", "שבאין", "בשל", "הדיוט", "לא", "נהנין", "ולא", "מועלין"] ∧
     (words.drop 28).take 5 = ["יצא", "חוץ", "לשדה", "נהנין", "ממנו"]) ∧
    (rule .root b = rule .root (!b) ∧ (rule .spring b ≠ rule .root b ↔ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem wholeWood (b : Bool) :
    ((context14ap6.drop 1).take 4 = ["בגידולין", "הבאין", "לאחר", "מכאן"] ∧
     (words.drop 34).take 9 = ["הקן", "שבראש", "האילן", "של", "הקדש", "לא", "נהנין", "ולא", "מועלין"] ∧
     (words.drop 46).take 5 = ["המקדיש", "את", "החורש", "מועלין", "בכולו"]) ∧
    ((rule .nest b).1 = (rule .wood b).1 ∧ (rule .nest b).2 ≠ (rule .wood b).2) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.WaterRootsAndANest
