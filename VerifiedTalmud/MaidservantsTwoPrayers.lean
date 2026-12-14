import VerifiedTalmud.Catalog
/-! 104a:2–5. The first flag marks that she had seen his suffering, the second a prayer that the upper realms prevail. Before she saw it she prayed for the lower realms. He tore his garment and turned the tear behind him, then spoke of the angels prevailing. Both acts are needed for the tear to be hidden. -/
namespace Talmud.MaidservantsTwoPrayers
open Catalog

def paragraph2 : List String := ["ההוא", "יומא", "דנח", "נפשיה", "דרבי", "גזרו", "רבנן", "תעניתא", "ובעו", "רחמי", "ואמרי", "כל", "מאן", "דאמר", "נח", "נפשיה", "דר'", "ידקר", "בחרב"]
def paragraph3 : List String := ["סליקא", "אמתיה", "דרבי", "לאיגרא", "אמרה", "עליוני'", "מבקשין", "את", "רבי", "והתחתוני'", "מבקשין", "את", "רבי", "יהי", "רצון", "שיכופו", "תחתונים", "את", "העליונים", "כיון", "דחזאי", "כמה", "זימני", "דעייל", "לבית", "הכסא", "וחלץ", "תפילין", "ומנח", "להו", "וקמצטער", "אמרה", "יהי", "רצון", "שיכופו", "עליונים", "את", "התחתונים"]
def paragraph4 : List String := ["ולא", "הוו", "שתקי", "רבנן", "מלמיבעי", "רחמי", "שקלה", "כוזא", "שדייא", "מאיגרא", "[לארעא]", "אישתיקו", "מרחמי", "ונח", "נפשיה", "דרבי"]
def paragraph5 : List String := ["אמרו", "ליה", "רבנן", "לבר", "קפרא", "זיל", "עיין", "אזל", "אשכחיה", "דנח", "נפשיה", "קרעיה", "ללבושיה", "ואהדריה", "לקרעיה", "לאחוריה", "פתח", "ואמר", "אראלים", "ומצוקים", "אחזו", "בארון", "הקדש", "נצחו", "אראלים", "את", "המצוקים", "ונשבה", "ארון", "הקדש", "אמרו", "ליה", "נח", "נפשיה", "אמר", "להו", "אתון", "קאמריתו", "ואנא", "לא", "קאמינא"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev prayedFor (sawSuffering upperPrevail : Bool) := sawSuffering == upperPrevail
abbrev hiddenTear (tore turnedBack : Bool) := tore && turnedBack

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 3).take 2 = ["נפשיה", "דרבי"]) else
  if p = «bar-kappara» then decide ((words.drop 76).take 2 = ["לבר", "קפרא"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 32).take 6 = ["יהי", "רצון", "שיכופו", "תחתונים", "את", "העליונים"] ∧
     (words.drop 51).take 6 = ["יהי", "רצון", "שיכופו", "עליונים", "את", "התחתונים"]) ∧
    ((prayedFor false u = true ↔ u = false) ∧ (prayedFor true u = true ↔ u = true)) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (t b : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 84).take 5 = ["קרעיה", "ללבושיה", "ואהדריה", "לקרעיה", "לאחוריה"] ∧
     (words.drop 96).take 7 = ["נצחו", "אראלים", "את", "המצוקים", "ונשבה", "ארון", "הקדש"]) ∧
    (hiddenTear t b = true ↔ t = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases b <;> decide

end Talmud.MaidservantsTwoPrayers
