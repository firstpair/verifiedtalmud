import VerifiedTalmud.Catalog
/-! 170a:11. A true flag denotes Rabban Shimon ben Gamliel, who divides. Rabbi instead has the document ratified through its signatories. Let v be the amount in the document and h a half share. -/
namespace Talmud.DisputedLoanDocument
open Catalog

def words : List String := ["והא", "איפכא", "שמעינן", "להו", "דתניא", "שנים", "אדוקין", "בשטר", "מלוה", "אומר", "שלי", "הוא", "ונפל", "ממני", "ומצאתו", "ולוה", "אומר", "שלך", "הוא", "ופרעתיו", "לך", "יתקיים", "השטר", "בחותמיו", "דברי", "רבי", "רבן", "שמעון", "בן", "גמליאל", "אומר", "יחלוקו"]

abbrev divides (rsgView : Bool) := rsgView

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 24).take 2 = ["דברי", "רבי"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 27).take 3 = ["שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 21).take 11 = ["יתקיים", "השטר", "בחותמיו", "דברי", "רבי", "רבן", "שמעון", "בן", "גמליאל", "אומר", "יחלוקו"]) ∧
    (divides a ≠ divides b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (v h : Nat) :
    (inPassage «rabi» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 5).take 3 = ["שנים", "אדוקין", "בשטר"]) ∧
    (v = 2*h → v - h = h) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.DisputedLoanDocument
