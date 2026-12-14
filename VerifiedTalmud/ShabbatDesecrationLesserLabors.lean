import VerifiedTalmud.Catalog
/-! 66a:3–5. One who performs a labor for which the intentional sinner is liable to karet and the unwitting one to a sin offering. The first flag says the act carries karet, the second that it carries a sin offering. Going beyond the Shabbat limit, on Rabbi Akiva’s view that it is a Torah prohibition, and kindling, on Rabbi Yosei’s view that it is a mere prohibition. The Tanna Rabbi Yosei is rabbi-yose-b-chalafta. The first flag says the act is going beyond the limit, the second that it is kindling. -/
namespace Talmud.ShabbatDesecrationLesserLabors
open Catalog

def paragraph3 : List String := ["מתני׳", "המחלל", "את", "השבת", "בדבר", "שחייבין", "על", "זדונו", "כרת", "ועל", "שגגתו", "חטאת:"]
def paragraph4 : List String := ["גמ׳", "מכלל", "דאיכא", "מידי", "דחילול", "שבת", "הוי", "ואין", "חייבין", "לא", "על", "שגגתו", "חטאת", "ולא", "על", "זדונו", "כרת", "מאי"]
def paragraph5 : List String := ["היא", "תחומין", "ואליבא", "דרבי", "עקיבא", "הבערה", "ואליבא", "דר'", "יוסי:"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev stoned (karetIfIntentional sinOfferingIfUnwitting : Bool) : Bool := karetIfIntentional && sinOfferingIfUnwitting
abbrev lesserDesecration (techuminOnAkiva kindlingOnYose : Bool) : Bool := techuminOnAkiva || kindlingOnYose

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 32).take 3 = ["ואליבא", "דרבי", "עקיבא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 36).take 3 = ["ואליבא", "דר'", "יוסי:"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 4).take 7 = ["בדבר", "שחייבין", "על", "זדונו", "כרת", "ועל", "שגגתו"]) ∧
    (stoned true true = true ∧ stoned false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (k t : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 30).take 6 = ["היא", "תחומין", "ואליבא", "דרבי", "עקיבא", "הבערה"]) ∧
    (lesserDesecration true k = true ∧ lesserDesecration t true = true ∧ lesserDesecration false false = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases t <;> decide

end Talmud.ShabbatDesecrationLesserLabors
