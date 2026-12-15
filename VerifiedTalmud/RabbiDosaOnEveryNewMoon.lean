import VerifiedTalmud.Catalog
/-! 40a:13–14. Rabbi Dosa stipulated in this way on the New Moons of the whole year, and the Sages did not agree with him; the flag marks a New Moon of the whole year, which only Rabbi Dosa accepts. If the practice is a condition, the Sages’ disagreement makes sense; if it were mere mention they would have no reason to object. The flag marks the whole-year case. Plain Rabbi Dosa of the Mishnah is taken as the catalog’s Rabbi Dosa. -/
namespace Talmud.RabbiDosaOnEveryNewMoon
open Catalog

def paragraph13 : List String := ["הכי", "נמי", "מסתברא", "מדקתני", "בברייתא", "וכן", "היה", "ר'", "דוסא", "עושה", "בראשי", "חדשים", "של", "כל", "השנה", "כולה", "ולא", "הודו", "לו"]
def paragraph14 : List String := ["אי", "אמרת", "בשלמא", "להתנות", "משום", "הכי", "לא", "הודו", "לו", "אלא", "אי", "אמרת", "להזכיר", "אמאי", "לא", "הודו", "לו"]

def words : List String := paragraph13 ++ paragraph14
abbrev acceptedCondition (p : Person) (allYear : Bool) : Bool := if p = «rabbi-dosa» then true else !allYear

def inPassage (p : Person) : Bool :=
  if p = «rabbi-dosa» then decide ((words.drop 7).take 2 = ["ר'", "דוסא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-dosa» = true ∧
     (words.drop 16).take 3 = ["ולא", "הודו", "לו"]) ∧
    (acceptedCondition «rabbi-dosa» a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-dosa» = true ∧
     (words.drop 19).take 9 = ["אי", "אמרת", "בשלמא", "להתנות", "משום", "הכי", "לא", "הודו", "לו"]) ∧
    (acceptedCondition «rabbi-dosa» true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.RabbiDosaOnEveryNewMoon
