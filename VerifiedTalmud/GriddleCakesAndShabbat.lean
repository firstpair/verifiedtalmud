import VerifiedTalmud.Catalog
/-! 96a:3–4. The flag marks a labor that could have been done before Shabbat. A true flag marks work inside the Temple court. -/
namespace Talmud.GriddleCakesAndShabbat
open Catalog

def paragraph3 : List String := ["מתני׳", "חביתי", "כהן", "גדול", "לישתן", "ועריכתן", "ואפייתן", "בפנים", "ודוחות", "את", "השבת", "טחינתן", "והרקדתן", "אינו", "דוחה", "את", "השבת", "כלל", "אמר", "רבי", "עקיבא", "כל", "מלאכה", "שאפשר", "לעשותה", "מערב", "שבת", "אינה", "דוחה", "את", "השבת", "ושאי", "אפשר", "לה", "לעשותה", "מערב", "שבת", "דוחה", "את", "השבת"]
def paragraph4 : List String := ["כל", "המנחות", "יש", "בהן", "מעשה", "כלי", "בפנים", "ואין", "בהן", "מעשה", "כלי", "בחוץ"]

def words : List String := paragraph3 ++ paragraph4
abbrev overridesShabbat (possibleBefore : Bool) := !possibleBefore
abbrev vesselStage (inside : Bool) := inside

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 20).take 1 = ["עקיבא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 21).take 10 = ["כל", "מלאכה", "שאפשר", "לעשותה", "מערב", "שבת", "אינה", "דוחה", "את", "השבת"]) ∧
    (overridesShabbat p = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 40).take 12 = ["כל", "המנחות", "יש", "בהן", "מעשה", "כלי", "בפנים", "ואין", "בהן", "מעשה", "כלי", "בחוץ"]) ∧
    (vesselStage i = true ↔ i = true ∧ vesselStage false = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.GriddleCakesAndShabbat
