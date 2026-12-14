import VerifiedTalmud.Catalog
/-! 8a:7–8. The flags record that the place is a hole and that use with difficulty counts as use. Rava holds it does not. A basket ten handbreadths high and four wide is a private domain; taller or wider ones are too. -/
namespace Talmud.HoleInThePublicDomain
open Catalog

def paragraph7 : List String := ["א\"ל", "אביי", "לרב", "יוסף", "גומא", "מאי", "אמר", "ליה", "וכן", "בגומא", "רבא", "אמר", "בגומא", "לא", "מ\"ט", "תשמיש", "על", "ידי", "הדחק", "לא", "שמיה", "תשמיש"]
def paragraph8 : List String := ["איתיביה", "רב", "אדא", "בר", "מתנא", "לרבא", "היתה", "קופתו", "מונחת", "ברה\"ר", "גבוהה", "עשרה", "ורחבה", "ד'", "אין", "מטלטלין", "לא", "מתוכה", "לרה\"ר", "ולא", "מרשות", "הרבים", "לתוכה", "פחות", "מכן", "מטלטלין", "וכן", "בגומא", "מאי", "לאו", "אסיפא", "לא", "ארישא"]

def words : List String := paragraph7 ++ paragraph8
abbrev publicDomain (hole difficultUseCounts : Bool) := !hole || difficultUseCounts
abbrev privateDomain (height width : Nat) : Prop := 10 ≤ height ∧ 4 ≤ width

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 3 = ["אביי", "לרב", "יוסף"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 2).take 4 = ["לרב", "יוסף", "גומא", "מאי"]) else
  if p = «rava» then decide ((words.drop 10).take 4 = ["רבא", "אמר", "בגומא", "לא"]) else
  if p = «rav-adda-b-matna» then decide ((words.drop 23).take 5 = ["רב", "אדא", "בר", "מתנא", "לרבא"]) else
  false

theorem textualCase (h u : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-adda-b-matna» = true ∧
     (words.drop 10).take 4 = ["רבא", "אמר", "בגומא", "לא"]) ∧
    (publicDomain h u = false ↔ h = true ∧ u = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases u <;> decide

theorem consequence (h w : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-adda-b-matna» = true ∧
     (words.drop 32).take 4 = ["גבוהה", "עשרה", "ורחבה", "ד'"]) ∧
    (h ≥ 10 → w ≥ 4 → privateDomain h w) := by
  refine ⟨by decide, ?_⟩
  unfold privateDomain
  omega

end Talmud.HoleInThePublicDomain
