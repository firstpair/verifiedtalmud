import VerifiedTalmud.Catalog
/-! 36b:3–4. The Gemara counts nine differences and asks about the stated ten. The Gemara counts the unfitness of some judges and the court of twenty-three as one item added to the nine. -/
namespace Talmud.TenRulesCount
open Catalog

def paragraph3 : List String := ["מנא", "הני", "מילי", "אמר", "רב", "אחא", "בר", "פפא", "דאמר", "קרא", "(שמות", "כג,", "ו)", "לא", "תטה", "משפט", "אביונך", "בריבו", "משפט", "אביונך", "אי", "אתה", "מטה", "אבל", "אתה", "מטה", "משפט", "של", "שור", "הנסקל"]
def paragraph4 : List String := ["עשרה", "הא", "ט'", "הוו", "הא", "עשרה", "קתני", "משום", "דאין", "הכל", "כשרין", "ועשרים", "ושלשה", "חדא", "היא"]

def words : List String := paragraph3 ++ paragraph4


theorem textualCase (s f : Nat) :
    ((words.drop 30).take 4 = ["עשרה", "הא", "ט'", "הוו"]) ∧
    (s = 10 → f = 9 → s - f = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (f : Nat) :
    ((words.drop 41).take 4 = ["ועשרים", "ושלשה", "חדא", "היא"]) ∧
    (f = 9 → f + 1 = 10) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TenRulesCount
