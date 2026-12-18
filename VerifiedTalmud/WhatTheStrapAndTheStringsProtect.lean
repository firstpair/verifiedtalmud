import VerifiedTalmud.Catalog
/-! 54b:8–10. The strings mark ownership. The strap protects vessels. The preceding leg strap protects the animal’s stride. Distinguish purposes even where the rule about going out is shared. Classify the stated purposes of these four Sabbath restrictions only. Protecting an animal is compatible with exclusion in these examples. -/
namespace Talmud.WhatTheStrapAndTheStringsProtect
open Catalog

def paragraph8 : List String := ["ולא", "ברצועה", "שברגלו:", "דעבדי", "ליה", "לגיזרא:"]
def paragraph9 : List String := ["ואין", "התרנגולין", "יוצאין", "בחוטין:", "דעבדי", "ליה", "סימנא", "כי", "היכי", "דלא", "ליחלפו:"]
def paragraph10 : List String := ["ולא", "ברצועה:", "דעבדי", "ליה", "כי", "היכי", "דלא", "ליתברו", "מאני:", "ואין", "הזכרים", "יוצאין", "בעגלה:", "כי", "היכי", "דלא", "לחמטן", "אלייתיה:"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
inductive Gear1499 where | leg | strings | tether | wagon deriving DecidableEq
open Gear1499
def aim1499 : Gear1499 → String
  | leg => "stride"
  | strings => "ownership"
  | tether => "vessels"
  | wagon => "tail"
abbrev animal1499 (x : Gear1499) := aim1499 x = "stride" ∨ aim1499 x = "tail"

theorem textualCase  :
    ((words.drop 0).take 6 = ["ולא", "ברצועה", "שברגלו:", "דעבדי", "ליה", "לגיזרא:"] ∧
     (words.drop 10).take 7 = ["דעבדי", "ליה", "סימנא", "כי", "היכי", "דלא", "ליחלפו:"] ∧
     (words.drop 19).take 7 = ["דעבדי", "ליה", "כי", "היכי", "דלא", "ליתברו", "מאני:"]) ∧
    (aim1499 strings ≠ aim1499 tether ∧ aim1499 leg ≠ aim1499 tether ∧ ¬animal1499 strings ∧ ¬animal1499 tether) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g : Gear1499) :
    ((words.drop 26).take 9 = ["ואין", "הזכרים", "יוצאין", "בעגלה:", "כי", "היכי", "דלא", "לחמטן", "אלייתיה:"]) ∧
    (animal1499 g ↔ g = leg ∨ g = wagon) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.WhatTheStrapAndTheStringsProtect
