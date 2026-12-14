import VerifiedTalmud.Catalog
/-! 41a:17–18. The first flag marks that it may be female, the second that it is male; a firstborn offering must be male. The first flag marks that it may be male, the second a blemish; an unblemished male firstborn may not be slaughtered outside. For the hermaphrodite the Gemara proposes cutting a blemish in its female organ. -/
namespace Talmud.TumtumAndHermaphroditeNotSlaughtered
open Catalog

def paragraph17 : List String := ["בשלמא", "טומטום", "במקדש", "לא", "דילמא", "נקבה", "היא", "במדינה", "לא", "דילמא", "זכר", "הוא", "ולית", "בה", "מומא"]
def paragraph18 : List String := ["אלא", "אנדרוגינוס", "בשלמא", "במקדש", "לא", "דלמא", "נקבה", "היא", "אלא", "במדינה", "נמי", "נהי", "דזכר", "הוא", "תעשה", "נקבות", "חריץ", "וישחוט", "עלה"]

def words : List String := paragraph17 ++ paragraph18
abbrev slaughterInTemple (maybeFemale : Bool) (male : Bool) := !maybeFemale && male
abbrev slaughterOutside (maybeMale blemished : Bool) := !maybeMale || blemished

theorem textualCase (m : Bool) :
    ((words.drop 0).take 7 = ["בשלמא", "טומטום", "במקדש", "לא", "דילמא", "נקבה", "היא"]) ∧
    (slaughterInTemple true m = false ∧ slaughterInTemple false true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (b : Bool) :
    ((words.drop 7).take 8 = ["במדינה", "לא", "דילמא", "זכר", "הוא", "ולית", "בה", "מומא"]) ∧
    (slaughterOutside true false = false ∧ slaughterOutside true true = true ∧ slaughterOutside false b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TumtumAndHermaphroditeNotSlaughtered
