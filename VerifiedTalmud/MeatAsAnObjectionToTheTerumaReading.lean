import VerifiedTalmud.Catalog
/-! 34a:1. Represent the objection to the suggested reading under Rabbi Yehoshua. A category must contain the example used by the mishna. Consider just the meat objection. Passing it does not establish the alternative reading. -/
namespace Talmud.MeatAsAnObjectionToTheTerumaReading
open Catalog

def words : List String := ["בחולין", "שנעשו", "על", "טהרת", "תרומה", "ורבי", "יהושע", "לא", "ס\"ד", "דקתני", "בשר", "דאי", "בתרומה", "בשר", "מי", "איכא"]

abbrev fitsCategory (meat teruma : Bool) := !(meat && teruma)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 5).take 2 = ["ורבי", "יהושע"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 0).take 7 = ["בחולין", "שנעשו", "על", "טהרת", "תרומה", "ורבי", "יהושע"] ∧
     (words.drop 9).take 7 = ["דקתני", "בשר", "דאי", "בתרומה", "בשר", "מי", "איכא"]) ∧
    (fitsCategory true t = true ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 9).take 7 = ["דקתני", "בשר", "דאי", "בתרומה", "בשר", "מי", "איכא"]) ∧
    (fitsCategory m true ≠ fitsCategory m false ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MeatAsAnObjectionToTheTerumaReading
