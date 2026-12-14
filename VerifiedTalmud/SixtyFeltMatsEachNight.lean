import VerifiedTalmud.Catalog
/-! 84b:1–3. Sixty felt mats were brought in each evening and sixty basins of blood and pus were drawn from under him each morning, one for each mat. The first flag marks the evening, the second the hours of Torah study, when he sent the pains away so as not to neglect it. -/
namespace Talmud.SixtyFeltMatsEachNight
open Catalog

def paragraph1 : List String := ["ואפילו", "הכי", "לא", "סמך", "רבי", "אלעזר", "ברבי", "שמעון", "אדעתיה", "קביל", "עליה", "יסורי", "באורתא", "הוו", "מייכי", "ליה", "שיתין", "נמטי", "לצפרא", "נגדי", "מתותיה", "שיתין", "משיכלי", "דמא", "וכיבא"]
def paragraph2 : List String := ["למחר", "עבדה", "ליה", "דביתהו", "שיתין", "מיני", "לפדא", "ואכיל", "להו", "וברי", "ולא", "הות", "שבקא", "ליה", "דביתהו", "למיפק", "לבי", "מדרשא", "כי", "היכי", "דלא", "לדחקוהו", "רבנן"]
def paragraph3 : List String := ["באורתא", "אמר", "להו", "אחיי", "ורעיי", "בואו", "בצפרא", "אמר", "להו", "זילו", "מפני", "ביטול", "תורה", "יומא", "חד", "שמעה", "דביתהו", "אמרה", "ליה", "את", "קא", "מייתית", "להו", "עילויך", "כלית", "ממון", "של", "בית", "אבא", "אימרדה", "אזלה", "לבית", "נשא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev balanced (broughtIn takenOut : Nat) : Bool := broughtIn == takenOut
abbrev welcomesPain (evening studyTime : Bool) := evening && !studyTime

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 5).take 3 = ["אלעזר", "ברבי", "שמעון"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 12).take 13 = ["באורתא", "הוו", "מייכי", "ליה", "שיתין", "נמטי", "לצפרא", "נגדי", "מתותיה", "שיתין", "משיכלי", "דמא", "וכיבא"]) ∧
    (balanced 60 60 = true ∧ balanced 60 59 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 48).take 13 = ["באורתא", "אמר", "להו", "אחיי", "ורעיי", "בואו", "בצפרא", "אמר", "להו", "זילו", "מפני", "ביטול", "תורה"]) ∧
    (welcomesPain true false = true ∧ welcomesPain false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SixtyFeltMatsEachNight
