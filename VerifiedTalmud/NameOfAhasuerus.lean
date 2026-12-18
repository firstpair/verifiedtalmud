import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 11a:15–16. The flags pair what Nebuchadnezzar did with what Ahasuerus sought to do. One each from Rav, Shmuel, Rabbi Yoḥanan and Rabbi Ḥanina, taken here as Rabbi Ḥanina bar Ḥama. -/
namespace Talmud.NameOfAhasuerus
open Catalog

def paragraph15 : List String := ["אחשורוש", "אמר", "רב", "אחיו", "של", "ראש", "ובן", "גילו", "של", "ראש", "אחיו", "של", "ראש", "אחיו", "של", "נבוכדנצר", "הרשע", "שנקרא", "ראש", "שנאמר", "(דניאל", "ב,", "לח)", "אנת", "הוא", "רישא", "די", "דהבא", "בן", "גילו", "של", "ראש", "הוא", "הרג", "הוא", "ביקש", "להרוג", "הוא", "החריב", "הוא", "ביקש", "להחריב", "שנאמר", "(עזרא", "ד,", "ו)", "ובמלכות", "אחשורוש", "בתחלת", "מלכותו", "כתבו", "שטנה", "על", "יושבי", "יהודה", "וירושלם"]
def paragraph16 : List String := ["ושמואל", "אמר", "שהושחרו", "פניהם", "של", "ישראל", "בימיו", "כשולי", "קדרה", "ורבי", "יוחנן", "אמר", "כל", "שזוכרו", "אמר", "אח", "לראשו", "ורבי", "חנינא", "אמר", "שהכל", "נעשו", "רשין", "בימיו", "שנאמר", "(אסתר", "י,", "א)", "וישם", "המלך", "אחשורוש", "מס"]

def words : List String := paragraph15 ++ paragraph16
abbrev sameCharacter (firstKilled secondSoughtToKill firstDestroyed secondSoughtToDestroy : Bool) := firstKilled && secondSoughtToKill && firstDestroyed && secondSoughtToDestroy
abbrev readings : List String := ["אחיו של ראש", "הושחרו", "אח לראשו", "רשין"]

def inPassage (p : Person) : Bool :=
  if p = «ahasuerus» then decide ((words.drop 0).take 3 = ["אחשורוש", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 1).take 3 = ["אמר", "רב", "אחיו"]) else
  if p = «nebuchadnezzar» then decide ((words.drop 15).take 2 = ["נבוכדנצר", "הרשע"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 56).take 2 = ["ושמואל", "אמר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 65).take 3 = ["ורבי", "יוחנן", "אמר"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 73).take 3 = ["ורבי", "חנינא", "אמר"]) else
  false


def participant (p : Person) : Bool :=
  if p = «daniel» then decide ((paragraph15.drop 20).take 1 = ["(דניאל"]) else
  if p = «ezra» then decide ((paragraph15.drop 43).take 1 = ["(עזרא"]) else
  false

theorem textualCase (k d : Bool) :
    (participant «daniel» = true ∧
     participant «ezra» = true) ∧
    ((inPassage «ahasuerus» = true ∧
     inPassage «rav» = true ∧
     inPassage «nebuchadnezzar» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 32).take 10 = ["הוא", "הרג", "הוא", "ביקש", "להרוג", "הוא", "החריב", "הוא", "ביקש", "להחריב"]) ∧
    (sameCharacter true k true d = true ↔ (k = true ∧ d = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases k <;> cases d <;> decide

theorem consequence  :
    (participant «daniel» = true ∧
     participant «ezra» = true) ∧
    ((inPassage «ahasuerus» = true ∧
     inPassage «rav» = true ∧
     inPassage «nebuchadnezzar» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 76).take 4 = ["שהכל", "נעשו", "רשין", "בימיו"]) ∧
    (readings.length = 4)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NameOfAhasuerus
