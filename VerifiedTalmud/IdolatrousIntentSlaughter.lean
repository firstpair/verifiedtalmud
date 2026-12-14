import VerifiedTalmud.Catalog
/-! 39a:2. Count the sprinkling of the blood and the burning of the fat. A true flag selects Rabbi Shimon ben Lakish, who permits. -/
namespace Talmud.IdolatrousIntentSlaughter
open Catalog

def words : List String := ["אתמר", "השוחט", "את", "הבהמה", "לזרוק", "דמה", "לעבודת", "כוכבים", "ולהקטיר", "חלבה", "לעבודת", "כוכבים", "רבי", "יוחנן", "אמר", "פסולה", "ר\"ש", "בן", "לקיש", "אמר", "מותרת"]

abbrev fit (lakish : Bool) := lakish

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 13).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 17).take 2 = ["בן", "לקיש"]) else
  false

theorem textualCase (b f : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 4).take 8 = ["לזרוק", "דמה", "לעבודת", "כוכבים", "ולהקטיר", "חלבה", "לעבודת", "כוכבים"]) ∧
    (b = 1 → f = 1 → b + f = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 12).take 4 = ["רבי", "יוחנן", "אמר", "פסולה"] ∧
     (words.drop 17).take 4 = ["בן", "לקיש", "אמר", "מותרת"]) ∧
    (fit a ≠ fit b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.IdolatrousIntentSlaughter
