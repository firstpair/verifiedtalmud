import VerifiedTalmud.Catalog
/-! 72a:2–3. Your reaping, not a mitzva’s. Minimize effort. -/
namespace Talmud.ReapingForAMitzva
open Catalog

def paragraph2 : List String := ["קוצרין", "מפני", "הנטיעות", "ומפני", "בית", "האבל", "ומפני", "בית", "המדרש:", "מאי", "טעמא", "(ויקרא", "כג,", "י)", "קצירכם", "אמר", "רחמנא", "ולא", "קציר", "מצוה"]
def paragraph3 : List String := ["ולא", "יעשה", "כריכות", "אבל", "מניחן", "צבתים:", "מאי", "טעמא", "דכמה", "דאפשר", "לא", "טרחינן:"]

def words : List String := paragraph2 ++ paragraph3
abbrev permitted3960 : Bool := true

theorem textualCase  :
    ((words.drop 14).take 6 = ["קצירכם", "אמר", "רחמנא", "ולא", "קציר", "מצוה"]) ∧
    (permitted3960 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 28).take 4 = ["דכמה", "דאפשר", "לא", "טרחינן:"]) ∧
    (permitted3960 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReapingForAMitzva
