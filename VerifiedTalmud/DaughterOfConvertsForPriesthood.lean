import VerifiedTalmud.Catalog
/-! 77a:1–2. The first flag marks a father who is a ḥalal, the second a mother who is a ḥalala. Only the father’s status disqualifies the daughter. The first view, attributed in the Hebrew to Rabbi Eliezer ben Yaakov (not named here because the catalog cannot tell his two namesakes apart), disqualifies only the daughter of two converts. Rabbi Yose holds that even she is fit. -/
namespace Talmud.DaughterOfConvertsForPriesthood
open Catalog

def paragraph1 : List String := ["מתני׳", "בת", "חלל", "זכר", "פסולה", "מן", "הכהונה", "לעולם", "ישראל", "שנשא", "חללה", "בתו", "כשירה", "לכהונה", "חלל", "שנשא", "בת", "ישראל", "בתו", "פסולה", "לכהונה", "רבי", "יהודה", "אומר", "בת", "גר", "זכר", "כבת", "חלל", "זכר"]
def paragraph2 : List String := ["רבי", "אליעזר", "בן", "יעקב", "אומר", "ישראל", "שנשא", "גיורת", "בתו", "כשירה", "לכהונה", "וגר", "שנשא", "בת", "ישראל", "בתו", "כשירה", "לכהונה", "אבל", "גר", "שנשא", "גיורת", "בתו", "פסולה", "לכהונה", "אחד", "גר", "ואחד", "עבדים", "משוחררים", "אפי'", "עד", "י'", "דורות", "עד", "שתהא", "אמו", "מישראל", "ר'", "יוסי", "אומר", "אף", "גר", "שנשא", "גיורת", "בתו", "כשירה", "לכהונה"]

def words : List String := paragraph1 ++ paragraph2
abbrev unfitDaughter (fatherChalal motherChalala : Bool) := fatherChalal || (motherChalala && false)
abbrev unfitEliezer (fatherConvert motherConvert : Bool) := fatherConvert && motherConvert
abbrev unfitYose (fatherConvert motherConvert : Bool) := fatherConvert && motherConvert && false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 21).take 3 = ["רבי", "יהודה", "אומר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 68).take 3 = ["ר'", "יוסי", "אומר"]) else
  false

theorem textualCase (f m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 8).take 6 = ["ישראל", "שנשא", "חללה", "בתו", "כשירה", "לכהונה"]) ∧
    (unfitDaughter f m = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases m <;> decide

theorem consequence (f m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 48).take 7 = ["אבל", "גר", "שנשא", "גיורת", "בתו", "פסולה", "לכהונה"]) ∧
    ((unfitEliezer f m = true ↔ (f = true ∧ m = true)) ∧ unfitYose f m = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases m <;> decide

end Talmud.DaughterOfConvertsForPriesthood
