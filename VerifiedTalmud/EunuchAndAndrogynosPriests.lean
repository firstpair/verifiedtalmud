import VerifiedTalmud.Catalog
/-! 81a:3–4. The first flag marks a priestly husband, the second a valid marriage. A congenital eunuch’s marriage is valid, so his wife eats teruma; Rabbi Yosei and Rabbi Shimon say the same of an androgynos. An androgynos marries a woman but is not married by a man. Rabbi Yehuda is Rabbi Yehuda bar Il’ai and Rabbi Eliezer of the mishna is Rabbi Eliezer ben Hyrcanus; both are Tannaim. -/
namespace Talmud.EunuchAndAndrogynosPriests
open Catalog

def paragraph3 : List String := ["מתני׳", "סריס", "חמה", "כהן", "שנשא", "בת", "ישראל", "מאכילה", "בתרומה", "רבי", "יוסי", "ור\"ש", "אומרים", "אנדרוגינוס", "כהן", "שנשא", "בת", "ישראל", "מאכילה", "בתרומה"]
def paragraph4 : List String := ["ר'", "יהודה", "אומר", "טומטום", "שנקרע", "ונמצא", "זכר", "לא", "יחלוץ", "מפני", "שהוא", "כסריס", "אנדרוגינוס", "נושא", "אבל", "לא", "נישא", "ר'", "אליעזר", "אומר", "אנדרוגינוס", "חייבין", "עליו", "סקילה", "כזכר:"]

def words : List String := paragraph3 ++ paragraph4
abbrev feedsTeruma (priestHusband validMarriage : Bool) : Bool := priestHusband && validMarriage
abbrev mayMarryAs (asHusband androgynos : Bool) : Bool := !androgynos || asHusband

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 9).take 2 = ["רבי", "יוסי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 20).take 3 = ["ר'", "יהודה", "אומר"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 37).take 3 = ["ר'", "אליעזר", "אומר"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 1).take 8 = ["סריס", "חמה", "כהן", "שנשא", "בת", "ישראל", "מאכילה", "בתרומה"]) ∧
    (feedsTeruma true v = v ∧ feedsTeruma false v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 32).take 5 = ["אנדרוגינוס", "נושא", "אבל", "לא", "נישא"]) ∧
    (mayMarryAs true true = true ∧ mayMarryAs false true = false ∧ mayMarryAs false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EunuchAndAndrogynosPriests
