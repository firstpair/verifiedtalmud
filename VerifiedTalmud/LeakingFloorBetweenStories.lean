import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 117a:6–8. The first flag marks water that comes down from the upper story and the second the view that the one who causes damage must distance himself. Rabbi Ilai is read as the amora Rabbi Ilai II, who reports in the name of Rabbi Ḥiyya son of Rabbi Yose; the catalog has no entry for the latter. The first flag marks that the pit came first and the second that it is unknown which came first. Rabbi Yose is ben Ḥalafta, whose view in that mishna is cited. -/
namespace Talmud.LeakingFloorBetweenStories
open Catalog

def paragraph6 : List String := ["הנהו", "בי", "תרי", "דהוו", "דיירי", "חד", "עילאי", "וחד", "תתאי", "איפחית", "מעזיבה", "כי", "משי", "מיא", "עילאי", "אזלי", "ומזקי", "לתתאי", "מי", "מתקן", "ר'", "חייא", "בר", "אבא", "אמר", "העליון", "מתקן", "ור'", "אלעי", "משום", "ר'", "חייא", "בר'", "יוסי", "אמר", "התחתון", "מתקן", "וסימן", "(בראשית", "לט,", "א)", "ויוסף", "הורד", "מצרימה"]
def paragraph7 : List String := ["לימא", "ר'", "חייא", "בר", "אבא", "ורבי", "אלעי", "בפלוגתא", "דרבי", "יוסי", "ורבנן", "קמיפלגי", "למאן", "דאמר", "העליון", "מתקן", "קסבר", "על", "המזיק", "להרחיק", "את", "עצמו", "מן", "הניזק", "ומאן", "דאמר", "תחתון", "מתקן", "קסבר", "על", "הניזק", "להרחיק", "את", "עצמו", "מן", "המזיק"]
def paragraph8 : List String := ["ותיסברא", "רבי", "יוסי", "ורבנן", "לענין", "נזקין", "פליגי", "והא", "איפכא", "שמעינן", "להו", "דתנן", "מרחיקין", "את", "האילן", "מן", "הבור", "עשרים", "וחמש", "אמה", "ובחרוב", "ובשקמה", "חמשים", "אמה", "בין", "מלמעלה", "בין", "מן", "הצד", "אם", "הבור", "קדם", "קוצץ", "ונותן", "דמים", "אם", "האילן", "קדם", "לא", "יקוץ", "ספק", "זה", "קדם", "ספק", "זה", "קדם", "לא", "יקוץ"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev upperFixes (waterFromAbove injurerDistances : Bool) := waterFromAbove && injurerDistances
abbrev cuts (pitFirst doubt : Bool) := pitFirst && !doubt

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 21).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-ilai-(ii)» then decide ((words.drop 28).take 1 = ["אלעי"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 81).take 2 = ["רבי", "יוסי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-hiyya-son-of-rabbi-yosei» then decide ((paragraph6.drop 30).take 4 = ["ר'", "חייא", "בר'", "יוסי"]) else
  false

theorem textualCase (w d : Bool) :
    (participant «rabbi-hiyya-son-of-rabbi-yosei» = true) ∧
    ((inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-ilai-(ii)» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 20).take 7 = ["ר'", "חייא", "בר", "אבא", "אמר", "העליון", "מתקן"]) ∧
    (upperFixes w d = true ↔ w = true ∧ d = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases w <;> cases d <;> decide

theorem consequence (p d : Bool) :
    (participant «rabbi-hiyya-son-of-rabbi-yosei» = true) ∧
    ((inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-ilai-(ii)» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 109).take 6 = ["אם", "הבור", "קדם", "קוצץ", "ונותן", "דמים"] ∧
     (words.drop 120).take 8 = ["ספק", "זה", "קדם", "ספק", "זה", "קדם", "לא", "יקוץ"]) ∧
    (cuts p d = true ↔ p = true ∧ d = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> cases d <;> decide

end Talmud.LeakingFloorBetweenStories
