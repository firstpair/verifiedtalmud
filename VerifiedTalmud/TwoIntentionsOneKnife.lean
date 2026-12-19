import VerifiedTalmud.Catalog
/-! 40a:1. Consider joint action with a single knife. Mark an intention directed to one of the listed natural objects by true. In the mixed case the improper purpose is sufficient. Reversing the two intentions leaves this ground for invalidity unchanged. The model does not certify a slaughter when other defects are present. -/
namespace Talmud.TwoIntentionsOneKnife
open Catalog

def words : List String := ["שנים", "אוחזין", "בסכין", "ושוחטין", "אחד", "לשם", "אחד", "מכל", "אלו", "ואחד", "לשם", "דבר", "כשר", "שחיטתו", "פסולה:"]

def context39bp20 : List String := ["מתני׳", "השוחט", "לשם", "הרים", "לשם", "גבעות", "לשם", "ימים", "לשם", "נהרות", "לשם", "מדברות", "שחיטתו", "פסולה"]
def disqualified (a b : Bool) := a || b

theorem textualCase  :
    ((words.drop 0).take 4 = ["שנים", "אוחזין", "בסכין", "ושוחטין"] ∧
     (words.drop 4).take 9 = ["אחד", "לשם", "אחד", "מכל", "אלו", "ואחד", "לשם", "דבר", "כשר"]) ∧
    (((context39bp20.drop 1).take 13 = ["השוחט", "לשם", "הרים", "לשם", "גבעות", "לשם", "ימים", "לשם", "נהרות", "לשם", "מדברות", "שחיטתו", "פסולה"]) ∧ (disqualified true false = true ∧ disqualified false true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    ((words.drop 13).take 2 = ["שחיטתו", "פסולה:"]) ∧
    (((context39bp20.drop 1).take 13 = ["השוחט", "לשם", "הרים", "לשם", "גבעות", "לשם", "ימים", "לשם", "נהרות", "לשם", "מדברות", "שחיטתו", "פסולה"]) ∧ (disqualified a b = disqualified b a ∧ (disqualified a b = false ↔ a = false ∧ b = false))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TwoIntentionsOneKnife
