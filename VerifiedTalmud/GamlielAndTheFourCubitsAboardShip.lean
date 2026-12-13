import VerifiedTalmud.Catalog
/-! 41b:8–9. For a linear route confined to an enclosure, compare the whole length with the lesser of four cubits and that length. Only a route longer than four cubits separates the two limits. Allow a person to walk less than the permitted limit. Every walk of at most four cubits within the ship fits both models, so voluntary restraint by itself does not establish the stricter legal limit. -/
namespace Talmud.GamlielAndTheFourCubitsAboardShip
open Catalog

def paragraph8 : List String := ["הוליכוהו", "לעיר", "אחרת", "נתנוהו", "בדיר", "או", "בסהר", "ר\"ג", "ור'", "אלעזר", "בן", "עזריה", "אומרים", "מהלך", "את", "כולה", "רבי", "יהושע", "ור\"ע", "אומרים", "אין", "לו", "אלא", "ד'", "אמות:"]
def paragraph9 : List String := ["מעשה", "שבאו", "מפלנדרסין", "והפליגה", "ספינתם", "בים", "ר\"ג", "ורבי", "אלעזר", "בן", "עזריה", "הלכו", "את", "כולה", "ר'", "יהושע", "ור\"ע", "לא", "זזו", "מד\"א", "שרצו", "להחמיר", "על", "עצמן"]

def words : List String := paragraph8 ++ paragraph9
def travel (whole : Bool) (length : Nat) := if whole then length else min 4 length

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 7).take 1 = ["ר\"ג"]) else
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 9).take 3 = ["אלעזר", "בן", "עזריה"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 16).take 2 = ["רבי", "יהושע"]) else
  if p = «rabbi-akiva» then decide ((words.drop 18).take 1 = ["ור\"ע"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 13).take 3 = ["מהלך", "את", "כולה"] ∧
     (words.drop 20).take 5 = ["אין", "לו", "אלא", "ד'", "אמות:"]) ∧
    (travel true n ≠ travel false n ↔ 4 < n) := by
  refine ⟨by decide, ?_⟩
  simp [travel]; omega

theorem consequence (n x : Nat) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 36).take 3 = ["הלכו", "את", "כולה"] ∧
     (words.drop 42).take 7 = ["לא", "זזו", "מד\"א", "שרצו", "להחמיר", "על", "עצמן"]) ∧
    (x ≤ n → ((x ≤ travel true n ∧ x ≤ travel false n) ↔ x ≤ 4)) := by
  refine ⟨by decide, ?_⟩
  simp [travel]; omega

end Talmud.GamlielAndTheFourCubitsAboardShip
