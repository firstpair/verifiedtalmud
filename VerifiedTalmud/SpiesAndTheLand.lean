import VerifiedTalmud.Catalog
/-! 35a:7–8. Let s and t measure the two strengths compared in the spies’ words as Rabbi Ḥanina bar Pappa reads them. A true value stands for a favourable reading of the same event. -/
namespace Talmud.SpiesAndTheLand
open Catalog

def paragraph7 : List String := ["והאנשים", "אשר", "עלו", "עמו", "אמרו", "לא", "נוכל", "וגו'", "אמר", "רבי", "חנינא", "בר", "פפא", "דבר", "גדול", "דברו", "מרגלים", "באותה", "שעה", "כי", "חזק", "הוא", "ממנו", "אל", "תקרי", "ממנו", "אלא", "ממנו", "כביכול", "אפילו", "בעל", "הבית", "אינו", "יכול", "להוציא", "כליו", "משם"]
def paragraph8 : List String := ["(במדבר", "יג,", "לב)", "ארץ", "אוכלת", "יושביה", "היא", "דרש", "רבא", "אמר", "הקב\"ה", "אני", "חשבתיה", "לטובה", "והם", "חשבו", "לרעה", "אני", "חשבתיה", "לטובה", "דכל", "היכא", "דמטו", "מת", "חשיבא", "דידהו", "כי", "היכי", "דניטרדו", "ולא", "לשאלו", "אבתרייהו", "ואיכא", "דאמרי", "איוב", "נח", "נפשיה", "ואטרידו", "כולי", "עלמא", "בהספידא", "הם", "חשבו", "לרעה", "ארץ", "אוכלת", "יושביה", "היא"]

def words : List String := paragraph7 ++ paragraph8
abbrev agree (divineView humanView : Bool) := divineView == humanView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-pappa» then decide ((words.drop 10).take 3 = ["חנינא", "בר", "פפא"]) else
  if p = «rava» then decide ((words.drop 44).take 2 = ["דרש", "רבא"]) else
  if p = «job-of-uz» then decide ((words.drop 71).take 1 = ["איוב"]) else
  false

theorem textualCase (s t : Nat) :
    (inPassage «rabbi-hanina-b-pappa» = true ∧
     inPassage «rava» = true ∧
     inPassage «job-of-uz» = true ∧
     (words.drop 29).take 8 = ["אפילו", "בעל", "הבית", "אינו", "יכול", "להוציא", "כליו", "משם"]) ∧
    (s < t → ¬ t ≤ s) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rabbi-hanina-b-pappa» = true ∧
     inPassage «rava» = true ∧
     inPassage «job-of-uz» = true ∧
     (words.drop 48).take 6 = ["אני", "חשבתיה", "לטובה", "והם", "חשבו", "לרעה"]) ∧
    (agree true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SpiesAndTheLand
