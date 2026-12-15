import VerifiedTalmud.Catalog
/-! 12a:9–10. To include both the animal tithe and the grain tithe. To the year that is ending; those picked after sunset belong to the new year. -/
namespace Talmud.VegetablesPickedBeforeSunset
open Catalog

def paragraph9 : List String := ["וליתני", "מעשר", "אחד", "מעשר", "בהמה", "ואחד", "מעשר", "דגן", "וליתני", "ירק", "תרי", "גווני", "ירק", "דתנן", "ירק", "הנאגד", "משיאגד", "ושאינו", "נאגד", "משימלא", "את", "הכלי"]
def paragraph10 : List String := ["ת\"ר", "ליקט", "ירק", "ערב", "ראש", "השנה", "עד", "שלא", "תבא", "השמש", "וחזר", "וליקט"]

def words : List String := paragraph9 ++ paragraph10
abbrev tithesCounted (animal grain : Bool) : Nat := (if animal then 1 else 0) + (if grain then 1 else 0)
abbrev yearOf (beforeSunset : Bool) (year : Nat) : Nat := if beforeSunset then year else year + 1

theorem textualCase  :
    ((words.drop 2).take 6 = ["אחד", "מעשר", "בהמה", "ואחד", "מעשר", "דגן"]) ∧
    (tithesCounted true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (y : Nat) :
    ((words.drop 23).take 9 = ["ליקט", "ירק", "ערב", "ראש", "השנה", "עד", "שלא", "תבא", "השמש"]) ∧
    (yearOf true y = y ∧ yearOf false y = y + 1) := by
  refine ⟨by decide, ?_⟩
  simp [yearOf]

end Talmud.VegetablesPickedBeforeSunset
