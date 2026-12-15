import VerifiedTalmud.Catalog
/-! 18a:26–28. The flags mark the face view and that “built” is read as braiding. On the tail view “built” is plain; on the face view the verse is explained only by an added reading. Reading 1 is braiding Eve’s hair (Rabbi Shimon ben Menasya, from the coastal towns’ word for braids), 2 is building her like a storehouse (Rav Ḥisda). The readings differ. -/
namespace Talmud.BuiltTheRibIntoEve
open Catalog

def paragraph26 : List String := ["בשלמא", "למ\"ד", "זנב", "היינו", "דכתיב", "ויבן", "אלא", "למ\"ד", "פרצוף", "מאי", "ויבן"]
def paragraph27 : List String := ["לכדר'", "שמעון", "בן", "מנסיא", "דדריש", "ר\"ש", "בן", "מנסיא", "ויבן", "ה'", "אלהים", "את", "הצלע", "מלמד", "שקילעה", "הקב\"ה", "לחוה", "והביאה", "לאדם", "הראשון", "שכן", "בכרכי", "הים", "קורין", "לקלעיתא", "בנייתא"]
def paragraph28 : List String := ["דבר", "אחר", "ויבן", "ה'", "אלהים", "אמר", "רב", "חסדא", "ואמרי", "לה", "במתניתא", "תנא", "מלמד", "שבנאה", "הקב\"ה", "לחוה", "כבניין"]

def words : List String := paragraph26 ++ paragraph27 ++ paragraph28
abbrev verseExplained (faceView braided : Bool) : Bool := !faceView || braided
abbrev explanationOf (p : Person) : Nat := if p = «rabbi-shimon-b-menasya» then 1 else if p = «rav-chisda» then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-menasya» then decide ((words.drop 16).take 3 = ["ר\"ש", "בן", "מנסיא"]) else
  if p = «rav-chisda» then decide ((words.drop 43).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (f b : Bool) :
    (inPassage «rabbi-shimon-b-menasya» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 6).take 5 = ["אלא", "למ\"ד", "פרצוף", "מאי", "ויבן"]) ∧
    (verseExplained f b = false ↔ f = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-menasya» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 25).take 3 = ["שקילעה", "הקב\"ה", "לחוה"]) ∧
    (explanationOf «rabbi-shimon-b-menasya» = 1 ∧ explanationOf «rav-chisda» = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BuiltTheRibIntoEve
