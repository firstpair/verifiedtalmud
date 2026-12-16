import VerifiedTalmud.Catalog
/-! 63b:1. The historical classification distinguishes refusal from inability. Inability to work removes the task ground, leaving the separate ground on which both agree. The aligned explanation identifies Rav Huna with the narrower view and Rabbi Yosei son of Rabbi Hanina with the inclusion of refusal of required tasks. -/
namespace Talmud.ThePointOfDisputeAboutTasks
open Catalog

def words : List String := ["אלא", "למאן", "דאמר", "ממלאכה", "חולה", "בת", "מלאכה", "היא", "אלא", "מתשמיש", "כולי", "עלמא", "לא", "פליגי", "דהויא", "מורדת", "כי", "פליגי", "ממלאכה", "מר", "סבר", "ממלאכה", "לא", "הויא", "מורדת", "ומר", "סבר", "ממלאכה", "נמי", "הויא", "מורדת:"]

abbrev disputed656 (yose marital tasks able : Bool) := marital || (yose && tasks && able)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 19).take 2 = ["מר", "סבר"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 25).take 2 = ["ומר", "סבר"]) else
  false

theorem textualCase (y m t : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 0).take 8 = ["אלא", "למאן", "דאמר", "ממלאכה", "חולה", "בת", "מלאכה", "היא"] ∧
     (words.drop 8).take 8 = ["אלא", "מתשמיש", "כולי", "עלמא", "לא", "פליגי", "דהויא", "מורדת"]) ∧
    (disputed656 y m t false = m) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases m <;> cases t <;> decide

theorem consequence (m t a : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 16).take 15 = ["כי", "פליגי", "ממלאכה", "מר", "סבר", "ממלאכה", "לא", "הויא", "מורדת", "ומר", "סבר", "ממלאכה", "נמי", "הויא", "מורדת:"]) ∧
    (disputed656 false m t a ≠ disputed656 true m t a ↔ m = false ∧ t = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases t <;> cases a <;> decide

end Talmud.ThePointOfDisputeAboutTasks
