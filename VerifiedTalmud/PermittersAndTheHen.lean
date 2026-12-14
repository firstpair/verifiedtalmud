import VerifiedTalmud.Catalog
/-! 4a:6–9. A true flag marks something that will become permitted in time. A true flag marks a hen that was slaughtered. -/
namespace Talmud.PermittersAndTheHen
open Catalog

def paragraph6 : List String := ["רב", "אשי", "אמר", "לעולם", "ספק", "יום", "טוב", "ספק", "חול", "הוי", "דבר", "שיש", "לו", "מתירין", "וכל", "דבר", "שיש", "לו", "מתירין", "אפילו", "בדרבנן", "לא", "בטיל"]
def paragraph7 : List String := ["תניא", "אחרים", "אומרים", "משום", "רבי", "אליעזר", "ביצה", "תאכל", "היא", "ואמה", "במאי", "עסקינן", "אילימא", "בתרנגולת", "העומדת", "לאכילה", "פשיטה", "דהיא", "ואמה", "שריא", "אלא", "בתרנגולת", "העומדת", "לגדל", "ביצים", "היא", "ואמה", "אסורה", "א\"ר", "זירא", "תאכל", "אגב", "אמה"]
def paragraph8 : List String := ["היכי", "דמי", "אמר", "אביי", "כגון", "שלקחה", "סתם", "נשחטה", "הובררה", "דלאכילה", "עומדת", "לא", "נשחטה", "הובררה", "דלגדל", "ביצים", "עומדת"]
def paragraph9 : List String := ["רב", "מרי", "אמר", "גוזמא", "קתני", "דתניא", "אחרים", "אומרים", "משום", "רבי", "אליעזר", "ביצה", "תאכל", "היא", "ואמה", "ואפרוח", "וקליפתו"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev nullified (hasPermitters : Bool) := !hasPermitters
abbrev forEating (slaughtered : Bool) := slaughtered

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 3 = ["רב", "אשי", "אמר"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 26).take 3 = ["משום", "רבי", "אליעזר"]) else
  if p = «abaye» then decide ((words.drop 59).take 1 = ["אביי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 14).take 9 = ["וכל", "דבר", "שיש", "לו", "מתירין", "אפילו", "בדרבנן", "לא", "בטיל"]) ∧
    (nullified h = false ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (s t : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 63).take 10 = ["נשחטה", "הובררה", "דלאכילה", "עומדת", "לא", "נשחטה", "הובררה", "דלגדל", "ביצים", "עומדת"]) ∧
    (forEating s ≠ forEating t ↔ s ≠ t) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

end Talmud.PermittersAndTheHen
