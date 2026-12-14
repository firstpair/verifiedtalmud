import VerifiedTalmud.Catalog
/-! 104a:5–6. The first flag marks flesh that remains, the second Rabbi Eliezer’s view, which requires sprinkling even without flesh. The first flag marks the view that blood counts without flesh; Rabbi Yehoshua rejects it, so a disqualified flesh (second flag) leaves the hide unaccepted. -/
namespace Talmud.BloodWithoutFleshAndTheHide
open Catalog

def paragraph5 : List String := ["רבי", "אליעזר", "אומר", "דם", "אע\"פ", "שאין", "בשר", "שנאמר", "(דברים", "יב,", "כז)", "ודם", "זבחיך", "ישפך", "א\"כ", "מה", "ת\"ל", "ועשית", "עולותיך", "הבשר", "והדם", "לומר", "לך", "מה", "דם", "בזריקה", "אף", "בשר", "בזריקה", "הא", "למדת", "שריוח", "יש", "בין", "כבש", "למזבח"]
def paragraph6 : List String := ["לימא", "מ\"ד", "הורצה", "כר\"א", "ומ\"ד", "לא", "הורצה", "כר'", "יהושע"]

def words : List String := paragraph5 ++ paragraph6
abbrev bloodSprinkled (fleshRemains eliezerView : Bool) := fleshRemains || eliezerView
abbrev hideAccepted (bloodAloneValid fleshDisqualified : Bool) := bloodAloneValid || !fleshDisqualified

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 0).take 4 = ["רבי", "אליעזר", "אומר", "דם"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 43).take 2 = ["כר'", "יהושע"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 11).take 3 = ["ודם", "זבחיך", "ישפך"]) ∧
    (bloodSprinkled false e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 41).take 4 = ["לא", "הורצה", "כר'", "יהושע"]) ∧
    (hideAccepted false d = !d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.BloodWithoutFleshAndTheHide
