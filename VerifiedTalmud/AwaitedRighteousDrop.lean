import VerifiedTalmud.Catalog
/-! 31a:20. The flags mark a drop from which a righteous person is formed and whether it has already come. Let c be the number already counted out of n. The exposition supplies no figures, so this states only the bookkeeping of a count. -/
namespace Talmud.AwaitedRighteousDrop
open Catalog

def words : List String := ["דרש", "רבי", "אבהו", "מאי", "דכתיב", "(במדבר", "כג,", "י)", "מי", "מנה", "עפר", "יעקב", "ומספר", "את", "רובע", "ישראל", "מלמד", "שהקב\"ה", "יושב", "וסופר", "את", "רביעיותיהם", "של", "ישראל", "מתי", "תבא", "טיפה", "שהצדיק", "נוצר", "הימנה"]

abbrev awaited (righteous arrived : Bool) := righteous && !arrived

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 2).take 1 = ["אבהו"]) else
  false

theorem textualCase (r a : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 24).take 6 = ["מתי", "תבא", "טיפה", "שהצדיק", "נוצר", "הימנה"]) ∧
    (awaited r a = true ↔ r = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases a <;> decide

theorem consequence (c n : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 18).take 6 = ["יושב", "וסופר", "את", "רביעיותיהם", "של", "ישראל"]) ∧
    (c ≤ n → (n - c) + c = n) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AwaitedRighteousDrop
