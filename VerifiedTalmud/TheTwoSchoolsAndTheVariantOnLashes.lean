import VerifiedTalmud.Catalog
/-! 141a:20. Rabbi Zeira questions the evidence offered for Rabbi Yehuda. Record the possibility of a negative wording and require attestation by one of the schools. With neither attestation, the purported proof fails regardless of polarity. For this objection apply the test stated by Rabbi Zeira across the page. An affirmative formulation supported by the school of Rabbi Ḥiyya or Rabbi Oshaya passes. The subsequent case of forgotten sheaves and the corner is explicitly reported by both. -/
namespace Talmud.TheTwoSchoolsAndTheVariantOnLashes
open Catalog

def words : List String := ["אמר", "ליה", "ר'", "זירא", "לאו", "אמינא", "לכו", "כל", "מתניתא", "דלא", "תניא", "בי"]
def context141ap19 : List String := ["תא", "שמע", "גנב", "וגזלן", "ישנן", "בכלל", "מלקות", "דברי", "רבי", "יהודה", "והא", "הכא", "דלאו", "שניתק", "לעשה", "הוא", "דרחמנא", "אמר", "(ויקרא", "יט,", "יג)", "לא", "תגזול", "(ויקרא", "ה,", "כג)", "והשיב", "את", "הגזלה", "שמע", "מינה", "טעמא", "דר'", "יהודה", "משום", "דקסבר", "לאו", "שניתק", "לעשה", "לוקין", "עליו"]
def context141bp1 : List String := ["רבי", "חייא", "ובי", "רבי", "אושעיא", "משבשתא", "היא", "ולא", "תותבו", "מינה", "בי", "מדרשא", "דלמא", "אינה", "בכלל", "מלקות", "ארבעים", "תניא"]
def context141bp2 : List String := ["ת\"ש", "דתני", "ר'", "אושעיא", "ור'", "חייא", "(דברים", "כד,", "יט)", "לא", "תשוב", "ושב", "(ויקרא", "יט,", "ט)", "לא", "תכלה", "וכלה", "ישנן", "בכלל", "מלקות", "ארבעים", "דברי", "רבי", "יהודה"]


def supports (first second affirmative : Bool) := (first || second) && affirmative

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 3).take 3 = ["זירא", "לאו", "אמינא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context141ap19.drop 7).take 3 = ["דברי", "רבי", "יהודה"]) else
  if p = «rabbi-chiyya» then decide ((context141bp1.drop 0).take 2 = ["רבי", "חייא"]) else
  if p = «rabbi-oshaya» then decide ((context141bp1.drop 2).take 3 = ["ובי", "רבי", "אושעיא"]) else
  false

theorem variant (a : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context141bp1.drop 12).take 6 = ["דלמא", "אינה", "בכלל", "מלקות", "ארבעים", "תניא"] ∧
     (words.drop 4).take 8 = ["לאו", "אמינא", "לכו", "כל", "מתניתא", "דלא", "תניא", "בי"]) ∧
    (supports false false a = false ∧ supports true true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem witnesses (x y : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (context141bp1.drop 12).take 6 = ["דלמא", "אינה", "בכלל", "מלקות", "ארבעים", "תניא"] ∧
     (context141bp2.drop 18).take 4 = ["ישנן", "בכלל", "מלקות", "ארבעים"] ∧
     (words.drop 7).take 5 = ["כל", "מתניתא", "דלא", "תניא", "בי"]) ∧
    ((supports x y true = true ↔ x = true ∨ y = true) ∧ supports true true false = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

end Talmud.TheTwoSchoolsAndTheVariantOnLashes
