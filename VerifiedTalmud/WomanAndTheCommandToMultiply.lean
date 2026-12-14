import VerifiedTalmud.Catalog
/-! 65b:3–5. The first flag says the person is a man, the second selects Rabbi Yoḥanan ben Beroka’s view. The first Tanna obligates only the man; Rabbi Yoḥanan ben Beroka obligates both. Rabbi Ile’a, who reports Rabbi Elazar son of Rabbi Shimon, is left unnamed because his catalog entry is uncertain. The first flag says the verb is singular, the second that God addresses Jacob. God told Jacob “be fruitful” in the singular. Rav Naḥman bar Yitzḥak reads “and conquer it” without the vav for the same point. -/
namespace Talmud.WomanAndTheCommandToMultiply
open Catalog

def paragraph3 : List String := ["מתני׳", "האיש", "מצווה", "על", "פריה", "ורביה", "אבל", "לא", "האשה", "רבי", "יוחנן", "בן", "ברוקה", "אומר", "על", "שניהם", "הוא", "אומר", "(בראשית", "א,", "כח)", "ויברך", "אותם", "אלהים", "ויאמר", "להם", "[אלהים]", "פרו", "ורבו:"]
def paragraph4 : List String := ["גמ׳", "מנא", "הני", "מילי", "אמר", "ר'", "אילעא", "משום", "ר'", "אלעזר", "בר'", "שמעון", "אמר", "קרא", "(בראשית", "א,", "כח)", "ומלאו", "את", "הארץ", "וכבשוה", "איש", "דרכו", "לכבש", "ואין", "אשה", "דרכה", "לכבש"]
def paragraph5 : List String := ["אדרבה", "וכבשוה", "תרתי", "משמע", "אמר", "רב", "נחמן", "בר", "יצחק", "וכבשה", "כתיב", "רב", "יוסף", "אמר", "מהכא", "(בראשית", "לה,", "יא)", "אני", "אל", "שדי", "פרה", "ורבה", "ולא", "קאמר", "פרו", "ורבו"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev commanded (isMan berokahView : Bool) := isMan || berokahView
abbrev singularCommand (singularVerb addressedToJacob : Bool) := singularVerb && addressedToJacob

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-berokah» then decide ((words.drop 9).take 5 = ["רבי", "יוחנן", "בן", "ברוקה", "אומר"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 37).take 4 = ["ר'", "אלעזר", "בר'", "שמעון"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 61).take 5 = ["אמר", "רב", "נחמן", "בר", "יצחק"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 68).take 4 = ["רב", "יוסף", "אמר", "מהכא"]) else
  false

theorem textualCase (m b : Bool) :
    (inPassage «rabbi-yohanan-b-berokah» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 1).take 8 = ["האיש", "מצווה", "על", "פריה", "ורביה", "אבל", "לא", "האשה"]) ∧
    (commanded m b = true ↔ m = true ∨ b = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases b <;> decide

theorem consequence (s j : Bool) :
    (inPassage «rabbi-yohanan-b-berokah» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 78).take 6 = ["פרה", "ורבה", "ולא", "קאמר", "פרו", "ורבו"]) ∧
    (singularCommand s j = true ↔ s = true ∧ j = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases j <;> decide

end Talmud.WomanAndTheCommandToMultiply
