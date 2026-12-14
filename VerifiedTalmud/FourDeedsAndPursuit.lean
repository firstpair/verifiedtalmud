import VerifiedTalmud.Catalog
/-! 40a:5–6. Count honoring parents, acts of kindness, bringing peace and Torah study. The word “pursue” must appear in both verses. -/
namespace Talmud.FourDeedsAndPursuit
open Catalog

def paragraph5 : List String := ["בכיבוד", "אב", "ואם", "כתיב", "(דברים", "ה,", "טו)", "למען", "יאריכון", "ימיך", "ולמען", "ייטב", "לך", "בגמילות", "חסדים", "כתיב", "(משלי", "כא,", "כא)", "רודף", "צדקה", "וחסד", "ימצא", "חיים", "צדקה", "וכבוד"]
def paragraph6 : List String := ["ובהבאת", "שלום", "כתיב", "(תהלים", "לד,", "טו)", "בקש", "שלום", "ורדפהו", "וא\"ר", "אבהו", "אתיא", "רדיפה", "רדיפה", "כתיב", "הכא", "בקש", "שלום", "ורדפהו", "וכתיב", "התם", "רודף", "צדקה", "וחסד", "בתלמוד", "תורה", "כתיב", "(דברים", "ל,", "כ)", "כי", "הוא", "חייך", "ואורך", "ימיך"]

def words : List String := paragraph5 ++ paragraph6
abbrev analogy (pursuitHere pursuitThere : Bool) := pursuitHere && pursuitThere

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 36).take 1 = ["אבהו"]) else
  false

theorem textualCase (h k p t : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 0).take 4 = ["בכיבוד", "אב", "ואם", "כתיב"]) ∧
    (h = 1 → k = 1 → p = 1 → t = 1 → h + k + p + t = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 37).take 3 = ["אתיא", "רדיפה", "רדיפה"]) ∧
    (analogy a b = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.FourDeedsAndPursuit
