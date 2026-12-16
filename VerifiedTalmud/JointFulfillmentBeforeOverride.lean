import VerifiedTalmud.Catalog
/-! 41a:1–2. Assume either alternative avoids the prohibition. Reish Lakish requires joint fulfillment when available. Given these two proposed alternatives, the override rules out both as sufficient ways to fulfill the shaving duty. -/
namespace Talmud.JointFulfillmentBeforeOverride
open Catalog

def paragraph1 : List String := ["ותו", "אי", "ס\"ד", "כי", "עביד", "במלקט", "וברהיטני", "מצוה", "קא", "עביד", "מדלא", "כתיב", "תער", "כר\"ל", "דאמר"]
def paragraph2 : List String := ["כל", "מקום", "שאתה", "מוצא", "עשה", "ולא", "תעשה", "אם", "אתה", "יכול", "לקיים", "את", "שניהם", "מוטב", "ואם", "לאו", "יבא", "עשה", "וידחה", "את", "לא", "תעשה"]

def words : List String := paragraph1 ++ paragraph2
abbrev override133 (tweezers plane : Bool) := !(tweezers || plane)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 13).take 1 = ["כר\"ל"]) else
  false

theorem textualCase (t p : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 5).take 5 = ["במלקט", "וברהיטני", "מצוה", "קא", "עביד"] ∧
     (words.drop 22).take 7 = ["אם", "אתה", "יכול", "לקיים", "את", "שניהם", "מוטב"]) ∧
    ((t || p) = true → override133 t p = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases p <;> decide

theorem consequence (t p : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 29).take 8 = ["ואם", "לאו", "יבא", "עשה", "וידחה", "את", "לא", "תעשה"]) ∧
    (override133 t p = true ↔ t = false ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases p <;> decide

end Talmud.JointFulfillmentBeforeOverride
