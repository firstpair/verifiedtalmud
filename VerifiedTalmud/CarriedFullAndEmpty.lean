import VerifiedTalmud.Catalog
/-! 96b:5, 96b:6–7, 96b:8. Test only Rabbi Yoḥanan’s comparison to a flat surface without a raised rim. Losing that comparison supplies no verdict of purity for the separate board. For the mobility condition on a wooden utensil consider both modes. Carrying it empty does not compensate for immobility when laden. Read Reish Lakish’s reference to the pure table with the account of lifting it loaded for pilgrims. With empty movement granted, this witness changes the classification exactly when full movement was previously missing. -/
namespace Talmud.CarriedFullAndEmpty
open Catalog

def paragraph5 : List String := ["לדברי", "האומר", "מסגרתו", "למעלה", "היתה", "טבלא", "המתהפכת", "תיבעי", "לך"]
def paragraph6 : List String := ["מכלל", "דשלחן", "בר", "קבולי", "טומאה", "הוא", "כלי", "עץ", "העשוי", "לנחת", "הוא", "וכל", "כלי", "עץ", "העשוי", "לנחת", "אין", "מקבל", "טומאה"]
def paragraph7 : List String := ["מאי", "טעמא", "דומיא", "דשק", "בעינן", "מה", "שק", "מטלטל", "מלא", "וריקן", "אף", "כל", "מטלטל", "מלא", "וריקן"]
def paragraph8 : List String := ["שלחן", "נמי", "מטלטל", "מלא", "וריקן", "כדריש", "לקיש", "דאמר", "ריש", "לקיש", "מאי", "דכתיב", "(ויקרא", "כד,", "ו)", "על", "השלחן", "הטהור", "טהור", "מכלל", "דאיכא", "טמא"]
def context96bp4 : List String := ["אמר", "ר'", "יוחנן", "לדברי", "האומר", "מסגרתו", "למטה", "היתה", "טבלא", "המתהפכת", "טמאה"]
def context96bp9 : List String := ["אלא", "מלמד", "שמגביהין", "אותו", "לעולי", "רגלים", "ומראין", "בו", "לחם", "ואומרים", "להם", "ראו", "חיבתכם", "לפני", "המקום"]
def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8

def portable (full empty : Bool) := full && empty
def comparable (rimAbove portableTable : Bool) := !rimAbove && portableTable

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context96bp4.drop 2).take 3 = ["יוחנן", "לדברי", "האומר"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 50).take 3 = ["דאמר", "ריש", "לקיש"]) else
  false

theorem rim (p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 7 = ["מסגרתו", "למעלה", "היתה", "טבלא", "המתהפכת", "תיבעי", "לך"]) ∧
    (comparable true p = false ∧ (comparable false p = true ↔ p = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem sack (f e : Bool) :
    ((words.drop 15).take 5 = ["כלי", "עץ", "העשוי", "לנחת", "הוא"] ∧
     (words.drop 33).take 5 = ["מה", "שק", "מטלטל", "מלא", "וריקן"]) ∧
    (portable f true = f ∧ portable false e = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases e <;> decide

theorem pilgrims (before : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (context96bp9.drop 2).take 7 = ["שמגביהין", "אותו", "לעולי", "רגלים", "ומראין", "בו", "לחם"] ∧
     (words.drop 43).take 5 = ["שלחן", "נמי", "מטלטל", "מלא", "וריקן"] ∧
     (words.drop 61).take 4 = ["טהור", "מכלל", "דאיכא", "טמא"]) ∧
    (portable true true ≠ portable before true ↔ before = false) := by
  refine ⟨by decide, ?_⟩
  cases before <;> decide

end Talmud.CarriedFullAndEmpty
