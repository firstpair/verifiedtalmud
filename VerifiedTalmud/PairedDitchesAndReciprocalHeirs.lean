import VerifiedTalmud.Catalog
/-! 108a:1, 108a:3, 108a:5. In the arrangement outside the fence keep the specified handbreadth gap. With the broad ditch alone the animal can stand in it, with the narrow ditch alone it can stand on the lip. Take the relation from the first person’s perspective. Receiving from the second and leaving to the second are separate flags. The list distinguishes both, either alone and neither. Avoiding a son’s premature death in the opening example favors sons inheriting. Preference for the derived rule favors the father. The mishna still grants both directions. -/
namespace Talmud.PairedDitchesAndReciprocalHeirs
open Catalog

def paragraph1 : List String := ["כדי", "שלא", "תהא", "חיה", "קופצת", "ולעביד", "חריץ", "ולא", "לעביד", "בן", "חריץ", "איידי", "דרווח", "קיימא", "בגויה", "וקפצה", "ולעביד", "בן", "חריץ", "ולא", "לעביד", "חריץ", "איידי", "דקטין", "קיימא", "אשפתיה", "וקפצה", "וכמה", "בין", "חריץ", "לבן", "חריץ", "טפח:"]
def paragraph3 : List String := ["מתני׳", "יש", "נוחלין", "ומנחילין", "ויש", "נוחלין", "ולא", "מנחילין", "מנחילין", "ולא", "נוחלין", "לא", "נוחלין", "ולא", "מנחילין"]
def paragraph5 : List String := ["גמ׳", "מאי", "שנא", "דקתני", "האב", "את", "הבנים", "ברישא", "ליתני", "הבנים", "את", "האב", "ברישא", "חדא", "דאתחולי", "בפורענותא", "לא", "מתחלינן"]
def context107bp9 : List String := ["מקבל", "עליו", "מקום", "גדר", "כו':", "תאנא", "חריץ", "מבחוץ", "ובן", "חריץ", "מבפנים", "וזה", "וזה", "אחורי", "גדר"]
def context108ap4 : List String := ["ואלו", "נוחלין", "ומנחילין", "האב", "את", "הבנים", "והבנים", "את", "האב", "והאחין", "מן", "האב", "נוחלין", "ומנחילין", "האיש", "את", "אמו", "והאיש", "את", "אשתו", "ובני", "אחיות", "נוחלין", "ולא", "מנחילין", "האשה", "את", "בניה", "והאשה", "את", "בעלה", "ואחי", "האם", "מנחילין", "ולא", "נוחלין", "והאחין", "מן", "האם", "לא", "נוחלין", "ולא", "מנחילין:"]
def context108bp2 : List String := ["ותנא", "איידי", "דאתיא", "ליה", "מדרשא", "חביבא", "ליה"]
def words : List String := paragraph1 ++ paragraph3 ++ paragraph5

def deters (outer inner : Bool) := outer && inner
def pairCode (inherits transmits : Bool) : Nat :=
  (if inherits then 2 else 0) + (if transmits then 1 else 0)
def fatherFirst (prioritizeDerivation : Bool) := prioritizeDerivation

theorem obstacles (wide narrow : Bool) :
    ((context107bp9.drop 6).take 5 = ["חריץ", "מבחוץ", "ובן", "חריץ", "מבפנים"] ∧
     (words.drop 11).take 5 = ["איידי", "דרווח", "קיימא", "בגויה", "וקפצה"] ∧
     (words.drop 22).take 5 = ["איידי", "דקטין", "קיימא", "אשפתיה", "וקפצה"] ∧
     (words.drop 32).take 1 = ["טפח:"]) ∧
    (deters wide false = false ∧ deters false narrow = false ∧ deters true true = true) := by
  refine ⟨by decide, ?_⟩
  cases wide <;> cases narrow <;> decide

theorem directions (a b c d : Bool) :
    ((context108ap4.drop 3).take 6 = ["האב", "את", "הבנים", "והבנים", "את", "האב"] ∧
     (words.drop 34).take 3 = ["יש", "נוחלין", "ומנחילין"] ∧
     (words.drop 44).take 4 = ["לא", "נוחלין", "ולא", "מנחילין"]) ∧
    ((pairCode a b = pairCode c d ↔ a = c ∧ b = d)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem ordering :
    ((context108ap4.drop 3).take 6 = ["האב", "את", "הבנים", "והבנים", "את", "האב"] ∧
     (context108bp2.drop 1).take 6 = ["איידי", "דאתיא", "ליה", "מדרשא", "חביבא", "ליה"] ∧
     (words.drop 56).take 5 = ["ליתני", "הבנים", "את", "האב", "ברישא"] ∧
     (words.drop 62).take 4 = ["דאתחולי", "בפורענותא", "לא", "מתחלינן"]) ∧
    (fatherFirst false ≠ fatherFirst true ∧ pairCode true true = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PairedDitchesAndReciprocalHeirs
