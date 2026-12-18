import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 6b:1–3. The first flag records that the verdict has been given; the second takes the view that compromise is forbidden at every stage. Before the verdict, on the view that permits it, compromise is allowed. He forbids compromise altogether, and Moses’ maxim that the law must pierce the mountain is cited in his support. Aaron, who loved and pursued peace, is the contrasting model of the following view and is not given a rule here. -/
namespace Talmud.CompromiseAfterTheVerdict
open Catalog

def paragraph1 : List String := ["נגמר", "הדין", "אי", "אתה", "רשאי", "לבצוע:"]
def paragraph2 : List String := ["סרמ\"ש", "בנק\"ש", "סימן:", "ר\"א", "בנו", "של", "רבי", "יוסי", "הגלילי", "אומר", "אסור", "לבצוע", "וכל", "הבוצע", "ה\"ז", "חוטא", "וכל", "המברך", "את", "הבוצע", "הרי", "זה", "מנאץ", "ועל", "זה", "נאמר", "(תהלים", "י,", "ג)", "בוצע", "ברך", "נאץ", "ה'"]
def paragraph3 : List String := ["אלא", "יקוב", "הדין", "את", "ההר", "שנאמר", "(דברים", "א,", "יז)", "כי", "המשפט", "לאלהים", "הוא", "וכן", "משה", "היה", "אומר", "יקוב", "הדין", "את", "ההר", "אבל", "אהרן", "אוהב", "שלום", "ורודף", "שלום", "ומשים", "שלום", "בין", "אדם", "לחבירו", "שנאמר", "(מלאכי", "ב,", "ו)", "תורת", "אמת", "היתה", "בפיהו", "ועולה", "לא", "נמצא", "בשפתיו", "בשלום", "ובמישור", "הלך", "אתי", "ורבים", "השיב", "מעון"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev mayCompromise (verdictGiven forbidsAlways : Bool) := !verdictGiven && !forbidsAlways

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-r-yose-hagelili» then decide ((words.drop 10).take 6 = ["בנו", "של", "רבי", "יוסי", "הגלילי", "אומר"]) else
  if p = «moses» then decide ((words.drop 52).take 4 = ["וכן", "משה", "היה", "אומר"]) else
  if p = «aaron» then decide ((words.drop 60).take 4 = ["אבל", "אהרן", "אוהב", "שלום"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((paragraph2.drop 6).take 3 = ["רבי", "יוסי", "הגלילי"]) else
  if p = «malachi» then decide ((paragraph3.drop 33).take 3 = ["(מלאכי", "ב,", "ו)"]) else
  false

theorem textualCase (f : Bool) :
    (participant «rabbi-yose-hagelili» = true ∧
     participant «malachi» = true) ∧
    ((inPassage «rabbi-eliezer-b-r-yose-hagelili» = true ∧
     inPassage «moses» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 0).take 5 = ["נגמר", "הדין", "אי", "אתה", "רשאי"]) ∧
    (mayCompromise true f = false ∧ mayCompromise false false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (v : Bool) :
    (participant «rabbi-yose-hagelili» = true ∧
     participant «malachi» = true) ∧
    ((inPassage «rabbi-eliezer-b-r-yose-hagelili» = true ∧
     inPassage «moses» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 16).take 4 = ["אסור", "לבצוע", "וכל", "הבוצע"]) ∧
    (mayCompromise v true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.CompromiseAfterTheVerdict
