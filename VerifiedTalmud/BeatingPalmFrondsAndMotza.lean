import VerifiedTalmud.Catalog
/-! 45a:3–4. The first flag marks Rabbi Yoḥanan ben Beroka’s view, the second the seventh day of Sukkot. He says palm fronds were beaten on the ground beside the altar, and the day was called the beating of fronds. The first flag marks a place exempt from the king’s tax, the second that it was a military colony. Because it was released from the tax it is called Motza, “removed”. -/
namespace Talmud.BeatingPalmFrondsAndMotza
open Catalog

def paragraph3 : List String := ["כמעשהו", "בחול", "כך", "מעשהו", "בשבת", "אלא", "שהיו", "מלקטין", "אותן", "מערב", "ומניחין", "אותן", "בגיגיות", "של", "זהב", "כדי", "שלא", "יכמושו", "ר'", "יוחנן", "בן", "ברוקה", "אומר", "חריות", "של", "דקל", "היו", "מביאין", "וחובטין", "אותן", "בקרקע", "בצדי", "המזבח", "ואותו", "היום", "נקרא", "חבוט", "חריות", "מיד", "תינוקות", "שומטין", "את", "לולביהן", "ואוכלין", "אתרוגיהן:"]
def paragraph4 : List String := ["גמ׳", "תנא", "מקום", "קלניא", "הוה", "ותנא", "דידן", "מ\"ט", "קרי", "ליה", "מוצא", "איידי", "דמיפק", "מכרגא", "דמלכא", "קרי", "ליה", "מוצא:"]

def words : List String := paragraph3 ++ paragraph4
abbrev beatPalms (yohananView seventhDay : Bool) : Bool := yohananView && seventhDay
abbrev calledMotza (exemptFromTax colony : Bool) : Bool := exemptFromTax || !colony

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-berokah» then decide ((words.drop 18).take 5 = ["ר'", "יוחנן", "בן", "ברוקה", "אומר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yohanan-b-berokah» = true ∧
     (words.drop 23).take 8 = ["חריות", "של", "דקל", "היו", "מביאין", "וחובטין", "אותן", "בקרקע"]) ∧
    (beatPalms true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yohanan-b-berokah» = true ∧
     (words.drop 56).take 7 = ["איידי", "דמיפק", "מכרגא", "דמלכא", "קרי", "ליה", "מוצא:"]) ∧
    (calledMotza true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.BeatingPalmFrondsAndMotza
