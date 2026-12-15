import VerifiedTalmud.Catalog
/-! 93b:10. Use one-based priority in the four-wife case. The anonymous ruling exempts the last. Keep priority unchanged and compare the oath requirements alone. -/
namespace Talmud.OathsInTheFourSettlementQueue
open Catalog

def words : List String := ["מתני׳", "מי", "שהיה", "נשוי", "ד'", "נשים", "ומת", "הראשונה", "קודמת", "לשניה", "ושניה", "לשלישית", "ושלישית", "לרביעית", "וראשונה", "נשבעת", "לשניה", "ושניה", "לשלישית", "ושלישית", "לרביעית", "והרביעית", "נפרעת", "שלא", "בשבועה", "בן", "ננס", "אומר", "וכי", "מפני", "שהיא", "אחרונה", "נשכרת", "אף", "היא", "לא", "תפרע", "אלא", "בשבועה"]

abbrev mustSwear (nannas : Bool) (place : Nat) : Prop := 1 ≤ place ∧ place ≤ 4 ∧ (place < 4 ∨ nannas = true)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-nannas» then decide ((words.drop 25).take 2 = ["בן", "ננס"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-shimon-b-nannas» = true ∧
     (words.drop 7).take 7 = ["הראשונה", "קודמת", "לשניה", "ושניה", "לשלישית", "ושלישית", "לרביעית"] ∧
     (words.drop 14).take 7 = ["וראשונה", "נשבעת", "לשניה", "ושניה", "לשלישית", "ושלישית", "לרביעית"]) ∧
    (mustSwear false n ↔ 1 ≤ n ∧ n+1 ≤ 4) := by
  refine ⟨by decide, ?_⟩
  simp [mustSwear]; omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-shimon-b-nannas» = true ∧
     (words.drop 21).take 18 = ["והרביעית", "נפרעת", "שלא", "בשבועה", "בן", "ננס", "אומר", "וכי", "מפני", "שהיא", "אחרונה", "נשכרת", "אף", "היא", "לא", "תפרע", "אלא", "בשבועה"]) ∧
    ((mustSwear true n ∧ ¬ mustSwear false n) ↔ n = 4) := by
  refine ⟨by decide, ?_⟩
  simp [mustSwear]; omega

end Talmud.OathsInTheFourSettlementQueue
