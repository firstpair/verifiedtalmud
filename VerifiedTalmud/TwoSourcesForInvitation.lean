import VerifiedTalmud.Catalog
/-! 48b:5–6. Both teachings identify the same first blessing with precisely this three-word gloss, once in each paragraph. The first gloss precedes the invitation in each paragraph. The later invitation alone precedes the independent psalm citation in the same paragraph. -/
namespace Talmud.TwoSourcesForInvitation
open Catalog

def paragraph5 : List String := ["תנו", "רבנן", "מנין", "לברכת", "המזון", "מן", "התורה", "שנאמר", "(דברים", "ח,", "י)", "ואכלת", "ושבעת", "וברכת", "זו", "ברכת", "הזן", "את", "ה'", "אלהיך", "זו", "ברכת", "הזמון", "על", "הארץ", "זו", "ברכת", "הארץ", "הטובה", "זו", "בונה", "ירושלים", "וכן", "הוא", "אומר", "(דברים", "ג,", "כה)", "ההר", "הטוב", "הזה", "והלבנון", "אשר", "נתן", "לך", "זו", "הטוב", "והמטיב", "אין", "לי", "אלא", "לאחריו", "לפניו", "מנין", "אמרת", "קל", "וחומר", "כשהוא", "שבע", "מברך", "כשהוא", "רעב", "לא", "כל", "שכן"]
def paragraph6 : List String := ["רבי", "אומר", "[אינו", "צריך]", "ואכלת", "ושבעת", "וברכת", "זו", "ברכת", "הזן", "אבל", "ברכת", "הזמון", "(תהלים", "לד,", "ד)", "מגדלו", "לה'", "אתי", "נפקא", "על", "הארץ", "זו", "ברכת", "הארץ", "הטובה", "זו", "בונה", "ירושלים", "וכן", "הוא", "אומר", "ההר", "הטוב", "הזה", "והלבנון", "הטוב", "והמטיב", "ביבנה", "תקנוה", "אין", "לי", "אלא", "לאחריו", "לפניו", "מנין", "תלמוד", "לומר", "אשר", "נתן", "לך", "משנתן", "לך"]

def words : List String := paragraph5 ++ paragraph6
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 14).take 3).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 65).take 2 = ["רבי", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 13).take 4 = ["וברכת", "זו", "ברכת", "הזן"] ∧
     (words.drop 81).take 4 = ["מגדלו", "לה'", "אתי", "נפקא"]) ∧
    (hits.length = 2 ∧ hits.headD 0 < paragraph5.length ∧ paragraph5.length ≤ hits.getLast?.getD 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     (words.drop 17).take 6 = ["את", "ה'", "אלהיך", "זו", "ברכת", "הזמון"] ∧
     (words.drop 75).take 3 = ["אבל", "ברכת", "הזמון"] ∧
     (words.drop 81).take 3 = ["מגדלו", "לה'", "אתי"]) ∧
    (hits.headD 0 < 20 ∧ hits.getLast?.getD 0 < 75 ∧ 75 < (81 : Nat)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoSourcesForInvitation
