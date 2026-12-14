import VerifiedTalmud.Catalog
/-! 111b:4–5. The flags mark Rabbi Elazar’s reading, neglect of Torah, and idol worship. On his reading the verse speaks of one who weakens himself from Torah. Rabbi Yoḥanan objects that the verse speaks of one who gives himself to idol worship, not of the unlearned. -/
namespace Talmud.ShadesWhoRiseNot
open Catalog

def paragraph4 : List String := ["אמר", "ר'", "אלעזר", "עמי", "הארצות", "אינן", "חיים", "שנאמר", "(ישעיהו", "כו,", "יד)", "מתים", "בל", "יחיו", "וגו'", "תניא", "נמי", "הכי", "מתים", "בל", "יחיו", "יכול", "לכל", "ת\"ל", "רפאים", "בל", "יקומו", "במרפה", "עצמו", "מדברי", "תורה", "הכתוב", "מדבר"]
def paragraph5 : List String := ["א\"ל", "ר'", "יוחנן", "לא", "ניחא", "למרייהו", "דאמרת", "להו", "הכי", "ההוא", "במרפה", "עצמו", "לעבודת", "כוכבים", "הוא", "דכתיב", "א\"ל", "מקרא", "אחר", "אני", "דורש", "דכתיב", "(ישעיהו", "כו,", "יט)", "כי", "טל", "אורות", "טליך", "וארץ", "רפאים", "תפיל", "כל", "המשתמש", "באור", "תורה", "אור", "תורה", "מחייהו", "וכל", "שאין", "משתמש", "באור", "תורה", "אין", "אור", "תורה", "מחייהו"]

def words : List String := paragraph4 ++ paragraph5
abbrev deniedRevival (elazarReading neglectsTorah idolater : Bool) : Bool := if elazarReading then neglectsTorah else idolater

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 2 = ["ר'", "אלעזר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 34).take 2 = ["ר'", "יוחנן"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 27).take 6 = ["במרפה", "עצמו", "מדברי", "תורה", "הכתוב", "מדבר"]) ∧
    (deniedRevival true true i = true ∧ deniedRevival true false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 43).take 6 = ["במרפה", "עצמו", "לעבודת", "כוכבים", "הוא", "דכתיב"]) ∧
    (deniedRevival false t true = true ∧ deniedRevival false t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ShadesWhoRiseNot
