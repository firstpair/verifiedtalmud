import VerifiedTalmud.Catalog
/-! 25a:11–12. Abraham, Isaac and Jacob, who are called upright. The hand set against the nape: both words are needed for the allusion. -/
namespace Talmud.BookOfTheUpright
open Catalog

def paragraph11 : List String := ["כתיב", "(שמואל", "ב", "א,", "יח)", "ויאמר", "ללמד", "בני", "יהודה", "קשת", "הנה", "כתובה", "על", "ספר", "הישר", "מאי", "ספר", "הישר", "א\"ר", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "זה", "ספר", "אברהם", "יצחק", "ויעקב", "שנקראו", "ישרים", "דכתיב", "בהו", "(במדבר", "כג,", "י)", "תמות", "נפשי", "מות", "ישרים", "ותהי", "אחריתי", "כמוהו"]
def paragraph12 : List String := ["והיכא", "רמיזא", "יהודה", "אתה", "יודוך", "אחיך", "ידך", "בעורף", "אויביך", "ואיזו", "היא", "מלחמה", "שצריכה", "יד", "כנגד", "עורף", "הוי", "אומר", "זו", "קשת"]

def words : List String := paragraph11 ++ paragraph12
abbrev alludesToBow (handNamed napeNamed : Bool) := handNamed && napeNamed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 19).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 23).take 1 = ["יוחנן"]) else
  false

theorem textualCase (abraham isaac jacob : Nat) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 24).take 7 = ["זה", "ספר", "אברהם", "יצחק", "ויעקב", "שנקראו", "ישרים"]) ∧
    (abraham = 1 → isaac = 1 → jacob = 1 → abraham + isaac + jacob = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (h n : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 52).take 11 = ["ואיזו", "היא", "מלחמה", "שצריכה", "יד", "כנגד", "עורף", "הוי", "אומר", "זו", "קשת"]) ∧
    (alludesToBow h n = true ↔ h = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases n <;> decide

end Talmud.BookOfTheUpright
