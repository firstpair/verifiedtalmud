import VerifiedTalmud.Catalog
/-! 33b:2. The question is whether Rabbi Elazar son of Rabbi Yose includes another cause besides slander. With untithed food as the proposed addition, only a food case without slander separates the hypotheses. Rabbi Yehuda’s account ends in speech. For the speech case either reading of Rabbi Elazar’s words gives the same result regardless of food. -/
namespace Talmud.YavneQuestionOfAlso
open Catalog

def words : List String := ["איבעיא", "להו", "רבי", "אלעזר", "ברבי", "יוסי", "על", "לשון", "הרע", "קאמר", "או", "דילמא", "אף", "על", "לשון", "הרע", "נמי", "קאמר", "ת\"ש", "כשנכנסו", "רבותינו", "לכרם", "ביבנה", "היה", "שם", "רבי", "יהודה", "ור'", "אלעזר", "בר'", "יוסי", "ור\"ש", "נשאלה", "שאלה", "זו", "בפניהם", "מכה", "זו", "מפני", "מה", "מתחלת", "בבני", "מעיים", "וגומרת", "בפה", "נענה", "רבי", "יהודה", "ברבי", "אלעאי", "ראש", "המדברים", "בכל", "מקום", "ואמר", "אע\"פ", "שכליות", "יועצות", "ולב", "מבין", "ולשון", "מחתך", "פה", "גומר", "נענה", "רבי", "אלעזר", "ברבי", "יוסי", "ואמר", "מפני", "שאוכלין", "בה", "דברים", "טמאין", "דברים", "טמאים", "סלקא", "דעתך", "אלא", "שאוכלין", "בה", "דברים", "שאינן", "מתוקנים", "נענה", "ר'", "שמעון", "ואמר", "בעון", "ביטול", "תורה"]

def proposed (inclusive speech tithe : Bool) := speech || (inclusive && tithe)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-yose» then decide ((words.drop 2).take 4 = ["רבי", "אלעזר", "ברבי", "יוסי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 46).take 4 = ["רבי", "יהודה", "ברבי", "אלעאי"]) else
  false

theorem textualCase (s t : Bool) :
    (inPassage «rabbi-elazar-b-yose» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 12 = ["על", "לשון", "הרע", "קאמר", "או", "דילמא", "אף", "על", "לשון", "הרע", "נמי", "קאמר"] ∧
     (words.drop 64).take 6 = ["נענה", "רבי", "אלעזר", "ברבי", "יוסי", "ואמר"] ∧
     (words.drop 79).take 6 = ["אלא", "שאוכלין", "בה", "דברים", "שאינן", "מתוקנים"]) ∧
    (proposed true s t ≠ proposed false s t ↔ s = false ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

theorem consequence (i t : Bool) :
    (inPassage «rabbi-elazar-b-yose» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 45).take 10 = ["נענה", "רבי", "יהודה", "ברבי", "אלעאי", "ראש", "המדברים", "בכל", "מקום", "ואמר"] ∧
     (words.drop 60).take 4 = ["ולשון", "מחתך", "פה", "גומר"]) ∧
    (proposed i true t = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases t <;> decide

end Talmud.YavneQuestionOfAlso
