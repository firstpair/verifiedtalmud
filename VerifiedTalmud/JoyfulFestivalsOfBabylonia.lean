import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 145b:14–15. The first flag marks a land included in the curse of Hosea 2:13, the second a Festival. Babylonia was not included in the curse, so its Festivals are joyful. Plain Rabbi Ḥanina, who speaks later in the paragraph, is taken to be Rabbi Ḥanina bar Ḥama. The first flag marks one native to the place, the second a Torah scholar. They are not natives, so they are known by their clothes; Rav Yosef then reads Isaiah 27:6 as praise of them. -/
namespace Talmud.JoyfulFestivalsOfBabylonia
open Catalog

def paragraph14 : List String := ["מפני", "מה", "מועדים", "שבבבל", "שמחים", "מפני", "שלא", "היו", "באותה", "קללה", "דכתיב", "(הושע", "ב,", "יג)", "והשבתי", "כל", "משושה", "חגה", "חדשה", "ושבתה", "וכל", "מועדה", "וכתיב", "(ישעיהו", "א,", "יד)", "חדשיכם", "ומועדיכם", "שנאה", "נפשי", "היו", "עלי", "לטורח", "מאי", "היו", "עלי", "לטורח", "א\"ר", "אלעזר", "אמר", "הקב\"ה", "לא", "דיין", "לישראל", "שחוטאין", "לפני", "אלא", "שמטריחין", "אותי", "לידע", "איזו", "גזירה", "קשה", "אביא", "עליהן", "א\"ר", "יצחק", "אין", "לך", "כל", "רגל", "ורגל", "שלא", "באתה", "בולשת", "לציפורי", "ואמר", "רבי", "חנינא", "אין", "לך", "כל", "רגל", "ורגל", "שלא", "בא", "לטבריה", "אגמון", "וקמטון", "ובעל", "זמורה"]
def paragraph15 : List String := ["מפני", "מה", "ת\"ח", "שבבבל", "מצויינין", "לפי", "שאינן", "בני", "מקומן", "דאמרי", "אינשי", "במתא", "שמאי", "בלא", "מתא", "תותבאי", "(ישעיהו", "כז,", "ו)", "הבאים", "ישרש", "יעקב", "יציץ", "ופרח", "ישראל", "תני", "רב", "יוסף", "אלו", "תלמידי", "חכמים", "שבבבל", "שעושין", "ציצין", "ופרחים", "לתורה"]

def words : List String := paragraph14 ++ paragraph15
abbrev joyful (cursed festival : Bool) : Bool := festival && !cursed
abbrev distinctGarb (native scholar : Bool) : Bool := scholar && !native

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 66).take 3 = ["ואמר", "רבי", "חנינא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 106).take 3 = ["תני", "רב", "יוסף"]) else
  false


def participant (p : Person) : Bool :=
  if p = «hoshea-(the-prophet)» then decide ((paragraph14.drop 11).take 3 = ["(הושע", "ב,", "יג)"]) else
  if p = «isaiah» then decide ((paragraph14.drop 23).take 3 = ["(ישעיהו", "א,", "יד)"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((paragraph14.drop 38).take 1 = ["אלעזר"]) else
  if p = «rabbi-yitzhak» then decide ((paragraph14.drop 56).take 1 = ["יצחק"]) else
  if p = «jacob» then decide ((paragraph15.drop 21).take 1 = ["יעקב"]) else
  false

theorem textualCase (f : Bool) :
    (participant «hoshea-(the-prophet)» = true ∧
     participant «isaiah» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-yitzhak» = true ∧
     participant «jacob» = true) ∧
    ((inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 5).take 5 = ["מפני", "שלא", "היו", "באותה", "קללה"]) ∧
    (joyful false f = f ∧ joyful true f = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (s : Bool) :
    (participant «hoshea-(the-prophet)» = true ∧
     participant «isaiah» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-yitzhak» = true ∧
     participant «jacob» = true) ∧
    ((inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 86).take 4 = ["לפי", "שאינן", "בני", "מקומן"]) ∧
    (distinctGarb false s = s ∧ distinctGarb true s = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.JoyfulFestivalsOfBabylonia
