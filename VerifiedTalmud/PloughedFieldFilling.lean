import VerifiedTalmud.Catalog
/-! 81b:2. Code building as zero and ploughing as one. Rav Huna’s rule concerns a ploughed field, where the labor is ploughing. -/
namespace Talmud.PloughedFieldFilling
open Catalog

def words : List String := ["אמר", "רב", "הונא", "אסור", "לפנות", "בשדה", "ניר", "בשבת", "מאי", "טעמא", "אילימא", "משום", "דוושא", "אפילו", "בחול", "נמי", "ואלא", "משום", "עשבים", "והאמר", "ריש", "לקיש", "צרור", "שעלו", "בו", "עשבים", "מותר", "לקנח", "בה", "והתולש", "ממנה", "בשבת", "חייב", "חטאת", "אלא", "דילמא", "נקיט", "מעילאי", "ושדא", "לתתאי", "ומיחייב", "משום", "דרבה", "דאמר", "רבה", "היתה", "לו", "גומא", "וטממה", "בבית", "חייב", "משום", "בונה", "בשדה", "חייב", "משום", "חורש"]

abbrev labor (inField : Bool) : Nat := if inField then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 2).take 1 = ["הונא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 20).take 2 = ["ריש", "לקיש"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 42).take 1 = ["דרבה"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 49).take 8 = ["בבית", "חייב", "משום", "בונה", "בשדה", "חייב", "משום", "חורש"]) ∧
    (labor f = 1 ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 3).take 5 = ["אסור", "לפנות", "בשדה", "ניר", "בשבת"]) ∧
    (labor a = labor b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.PloughedFieldFilling
