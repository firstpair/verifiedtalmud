import VerifiedTalmud.Catalog
/-! 37b:14. In the teaching of Rabbi Yishmael son of Rabbi Yoḥanan ben Beroka, the issue is ransom in place of a court sentence. Contrast a rule limited to categories lacking atonement for inadvertence with a comprehensive bar. In his proposal the inadvertent analogues differ in eligibility for atonement. Extending the bar removes that distinction for ransom in the intentional case. The ensuing objection to the need for the derivation remains separate. -/
namespace Talmud.WhyRepeatTheRansomExclusion
open Catalog

def words : List String := ["ולא", "ממילא", "מלא", "תקחו", "כופר", "שמעת", "מינה", "לא", "תשקול", "ממונא", "מיניה", "ותיפטריה", "כל", "חרם", "ל\"ל", "אמר", "רמי", "בר", "חמא", "איצטריך", "ס\"ד", "אמינא"]
def context37bp12 : List String := ["מיבעי", "ליה", "לכדתניא", "רבי", "ישמעאל", "בנו", "של", "ר'", "יוחנן", "בן", "ברוקה", "אומר", "לפי", "שמצינו", "למומתים", "בידי", "שמים", "שנותנין", "ממון", "ומתכפר", "להן", "שנאמר", "(שמות", "כא,", "ל)", "אם", "כופר", "יושת", "עליו", "יכול", "אף", "בידי", "אדם", "כן", "ת\"ל", "חרם", "מן", "האדם", "לא", "יפדה"]
def context37bp13 : List String := ["ואין", "לי", "אלא", "מיתות", "חמורות", "שלא", "ניתנה", "שגגתן", "לכפרה", "מיתות", "קלות", "שניתנה", "שגגתן", "לכפרה", "מנין", "ת\"ל", "כל", "חרם"]
def context38ap1 : List String := ["הני", "מילי", "היכא", "דהרגו", "דרך", "עלייה", "שלא", "ניתנה", "שגגתו", "לכפרה", "אבל", "הרגו", "דרך", "ירידה", "דניתנה", "שגגתו", "לכפרה", "אימא", "נישקול", "ממונא", "מיניה", "וניפטריה", "קמ\"ל"]


def barred (generalized inadvertentAtonement : Bool) :=
  generalized || !inadvertentAtonement

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 15).take 4 = ["אמר", "רמי", "בר", "חמא"]) else
  if p = «rabbi-yishmael-b-yohanan-b-berokah» then decide ((context37bp12.drop 3).take 4 = ["רבי", "ישמעאל", "בנו", "של"]) else
  if p = «rabbi-yohanan-b-berokah» then decide ((context37bp12.drop 8).take 3 = ["יוחנן", "בן", "ברוקה"]) else
  false

theorem scope (a : Bool) :
    (inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     inPassage «rabbi-yohanan-b-berokah» = true ∧
     (context37bp13.drop 9).take 5 = ["מיתות", "קלות", "שניתנה", "שגגתן", "לכפרה"] ∧
     (words.drop 0).take 7 = ["ולא", "ממילא", "מלא", "תקחו", "כופר", "שמעת", "מינה"] ∧
     (words.drop 12).take 3 = ["כל", "חרם", "ל\"ל"]) ∧
    (barred false a ≠ barred true a ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem direction (g : Bool) :
    (inPassage «rami-b-hama» = true ∧
     (context38ap1.drop 3).take 7 = ["דהרגו", "דרך", "עלייה", "שלא", "ניתנה", "שגגתו", "לכפרה"] ∧
     (context38ap1.drop 10).take 13 = ["אבל", "הרגו", "דרך", "ירידה", "דניתנה", "שגגתו", "לכפרה", "אימא", "נישקול", "ממונא", "מיניה", "וניפטריה", "קמ\"ל"] ∧
     (words.drop 15).take 7 = ["אמר", "רמי", "בר", "חמא", "איצטריך", "ס\"ד", "אמינא"]) ∧
    (barred g false = barred g true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.WhyRepeatTheRansomExclusion
