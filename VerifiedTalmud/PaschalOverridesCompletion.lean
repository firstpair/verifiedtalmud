import VerifiedTalmud.Catalog
/-! 59a:12–14. A positive command with excision overrides one without it; two commands without excision do not override one another. Rav Ḥisda, as Ravina reports, speaks of a bird sin offering, of which the altar receives only blood; Rav Pappa has the parts of an animal left overnight on top of the altar. -/
namespace Talmud.PaschalOverridesCompletion
open Catalog

def paragraph12 : List String := ["בשלמא", "לתנא", "קמא", "יבא", "עשה", "דפסח", "שיש", "בו", "כרת", "וידחה", "עשה", "דהשלמה", "שאין", "בו", "כרת", "אלא", "לר'", "ישמעאל", "בנו", "של", "ר'", "יוחנן", "בן", "ברוקה", "מאי", "אולמיה", "דהאי", "עשה", "מהאי", "עשה"]
def paragraph13 : List String := ["אמר", "רבינא", "אמר", "רב", "חסדא", "הכא", "בחטאת", "העוף", "עסקינן", "שאין", "למזבח", "אלא", "דמה"]
def paragraph14 : List String := ["רב", "פפא", "אמר", "אפילו", "תימא", "בחטאת", "בהמה", "מעלה", "ומלינה", "בראשו", "של", "מזבח"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev overrides (hasKaret otherHasKaret : Bool) := hasKaret && !otherHasKaret
abbrev keepsCompletion (onlyBloodForAltar leftOvernightOnAltar : Bool) := onlyBloodForAltar || leftOvernightOnAltar

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-yohanan-b-berokah» then decide ((words.drop 17).take 3 = ["ישמעאל", "בנו", "של"]) else
  if p = «rav-chisda» then decide ((words.drop 33).take 3 = ["רב", "חסדא", "הכא"]) else
  if p = «rav-pappa» then decide ((words.drop 43).take 3 = ["רב", "פפא", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 3).take 12 = ["יבא", "עשה", "דפסח", "שיש", "בו", "כרת", "וידחה", "עשה", "דהשלמה", "שאין", "בו", "כרת"]) ∧
    (overrides true false = true ∧ overrides false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 35).take 8 = ["הכא", "בחטאת", "העוף", "עסקינן", "שאין", "למזבח", "אלא", "דמה"] ∧
     (words.drop 46).take 9 = ["אפילו", "תימא", "בחטאת", "בהמה", "מעלה", "ומלינה", "בראשו", "של", "מזבח"]) ∧
    (keepsCompletion true l = true ∧ (keepsCompletion false l = true ↔ l = true)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.PaschalOverridesCompletion
