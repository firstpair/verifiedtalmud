import VerifiedTalmud.Catalog
/-! 153b:7–8. Forbidden. While moving. -/
namespace Talmud.PlacingOnTheMovingDonkey
open Catalog

def paragraph7 : List String := ["אמר", "מר", "אין", "עמו", "נכרי", "מניחו", "על", "החמור", "והלא", "מחמר", "ורחמנא", "אמר", "(שמות", "כ,", "ט)", "לא", "תעשה", "כל", "מלאכה"]
def paragraph8 : List String := ["א\"ר", "אדא", "בר", "אהבה", "מניחו", "עליה", "כשהיא", "מהלכת", "והא", "אי", "אפשר", "דלא", "קיימא", "להשתין", "מים", "ולהטיל", "גללים", "ואיכא", "עקירה", "והנחה", "כשהיא", "מהלכת", "מניחו", "עליה", "כשהיא", "עומדת", "נוטלו", "הימנה", "אי", "הכי", "אפילו", "חברו", "נמי"]

def words : List String := paragraph7 ++ paragraph8
abbrev moving4134 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rav-adda-b-ahavah-(i)» then decide ((words.drop 19).take 4 = ["א\"ר", "אדא", "בר", "אהבה"]) else
  false

theorem textualCase  :
    (inPassage «rav-adda-b-ahavah-(i)» = true ∧
     (words.drop 8).take 2 = ["והלא", "מחמר"]) ∧
    (moving4134 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-adda-b-ahavah-(i)» = true ∧
     (words.drop 23).take 4 = ["מניחו", "עליה", "כשהיא", "מהלכת"]) ∧
    (moving4134 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PlacingOnTheMovingDonkey
