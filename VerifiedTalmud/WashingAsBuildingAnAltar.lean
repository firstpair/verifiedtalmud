import VerifiedTalmud.Catalog
/-! 15a:1–2. He relieves himself, washes his hands, dons phylacteries and prays (with Shema); the last flag marks the prayer. The one who washes and prays; the second flag marks the prayer. Rava adds that it is also as if he immersed. -/
namespace Talmud.WashingAsBuildingAnAltar
open Catalog

def paragraph1 : List String := ["יפנה", "ויטול", "ידיו", "ויניח", "תפילין", "ויקרא", "ק\"ש", "ויתפלל", "וזו", "היא", "מלכות", "שמים", "שלמה"]
def paragraph2 : List String := ["א\"ר", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "כל", "הנפנה", "ונוטל", "ידיו", "ומניח", "תפילין", "וקורא", "ק\"ש", "ומתפלל", "מעלה", "עליו", "הכתוב", "כאלו", "בנה", "מזבח", "והקריב", "עליו", "קרבן", "דכתיב", "(תהלים", "כו,", "ו)", "ארחץ", "בנקיון", "כפי", "ואסובבה", "את", "מזבחך", "ה'", "א\"ל", "רבא", "לא", "סבר", "לה", "מר", "כאילו", "טבל", "דכתיב", "ארחץ", "[בנקיון]", "ולא", "כתב", "ארחיץ", "[כפי]"]

def words : List String := paragraph1 ++ paragraph2
abbrev completeKingdom (relieved washed tefillin prayed : Bool) := relieved && washed && tefillin && prayed
abbrev asAltar (washed prayed : Bool) := washed && prayed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 14).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 18).take 3 = ["יוחנן", "כל", "הנפנה"]) else
  if p = «rava» then decide ((words.drop 49).take 3 = ["רבא", "לא", "סבר"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rava» = true ∧
     (words.drop 8).take 5 = ["וזו", "היא", "מלכות", "שמים", "שלמה"]) ∧
    (completeKingdom true true true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rava» = true ∧
     (words.drop 31).take 6 = ["כאלו", "בנה", "מזבח", "והקריב", "עליו", "קרבן"]) ∧
    (asAltar true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.WashingAsBuildingAnAltar
