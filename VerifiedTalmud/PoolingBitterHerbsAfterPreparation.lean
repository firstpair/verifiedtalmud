import VerifiedTalmud.Catalog
/-! 39a:1–2. Take the five states as alternatives for the listed herbs at this stage of the discussion. Use a common subdivision for the portions and the threshold. Count only eligible material. -/
namespace Talmud.PoolingBitterHerbsAfterPreparation
open Catalog

def paragraph1 : List String := ["מתני׳", "ואלו", "ירקות", "שאדם", "יוצא", "בהן", "ידי", "חובתו", "בפסח", "בחזרת", "בתמכא", "ובחרחבינא", "ובעולשין", "ובמרור", "יוצאין", "בהן", "בין", "לחין", "בין", "יבשין", "אבל", "לא", "כבושין", "ולא", "שלוקין", "ולא", "מבושלין"]
def paragraph2 : List String := ["ומצטרפין", "לכזית", "ויוצאין", "בקלח", "שלהן", "ובדמאי", "ובמעשר", "ראשון", "שנטלה", "תרומתו", "ומעשר", "שני", "והקדש", "שנפדו:"]

def words : List String := paragraph1 ++ paragraph2
inductive State where | fresh | dry | pickled | overboiled | boiled deriving DecidableEq
abbrev counts (s : State) := s = .fresh ∨ s = .dry
abbrev enough (a b unitSize : Nat) := unitSize ≤ a + b

theorem textualCase (s : State) :
    ((words.drop 14).take 13 = ["יוצאין", "בהן", "בין", "לחין", "בין", "יבשין", "אבל", "לא", "כבושין", "ולא", "שלוקין", "ולא", "מבושלין"]) ∧
    (¬ counts s ↔ s = .pickled ∨ s = .overboiled ∨ s = .boiled) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a b k : Nat) :
    ((words.drop 27).take 2 = ["ומצטרפין", "לכזית"]) ∧
    (enough a b k ↔ k - a ≤ b) := by
  refine ⟨by decide, ?_⟩
  unfold enough
  omega

end Talmud.PoolingBitterHerbsAfterPreparation
