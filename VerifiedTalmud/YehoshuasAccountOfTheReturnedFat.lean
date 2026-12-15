import VerifiedTalmud.Catalog
/-! 134b:17. Distinguish the two locations on and inside the maw. Apply the reported return to the exterior fat as in the aligned translation. The entitlement precedes the voluntary transfer. -/
namespace Talmud.YehoshuasAccountOfTheReturnedFat
open Catalog

def words : List String := ["והלחיים", "למאי", "אתא", "להביא", "צמר", "שבראש", "כבשים", "ושער", "שבזקן", "תיישים", "והקבה", "למאי", "אתא", "להביא", "חלב", "שעל", "גבי", "הקבה", "וחלב", "שבתוך", "הקבה", "דאמר", "ר'", "יהושע", "כהנים", "נהגו", "בו", "עין", "יפה", "ונתנוהו", "לבעלים", "טעמא", "דנהגו", "הא", "לא", "נהגו", "דידיה", "הוא"]

abbrev included (onMaw inside : Bool) := onMaw || inside
abbrev retained (onMaw inside generous : Bool) := included onMaw inside && !(onMaw && generous)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 22).take 2 = ["ר'", "יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 13).take 8 = ["להביא", "חלב", "שעל", "גבי", "הקבה", "וחלב", "שבתוך", "הקבה"]) ∧
    (included true false = true ∧ included false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 21).take 10 = ["דאמר", "ר'", "יהושע", "כהנים", "נהגו", "בו", "עין", "יפה", "ונתנוהו", "לבעלים"] ∧
     (words.drop 33).take 5 = ["הא", "לא", "נהגו", "דידיה", "הוא"]) ∧
    (retained true false g = !g ∧ retained false true g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.YehoshuasAccountOfTheReturnedFat
