import VerifiedTalmud.Catalog
/-! 10b:10–11. The mishna assigns two Torah scholars lest the blood redeemer kill him on the road. The argument is the number of scholars assigned; two meet the requirement and one does not. The baraita has the scholars tell the redeemer that the killing was unintentional; Rabbi Meir (written ר"מ, the project convention for Rabbi Meir) says the killer speaks for himself. The first flag marks Rabbi Meir’s view, the second whether scholars are present: on his view the killer pleads whether or not they are there. -/
namespace Talmud.EscortsForTheFleeingKiller
open Catalog

def paragraph10 : List String := ["תנן", "מוסרין", "לו", "שני", "ת\"ח", "שמא", "יהרגנו", "בדרך", "וידברו", "אליו", "מאי", "לאו", "דמתרו", "ביה", "דאי", "קטיל", "בר", "קטלא", "הוא"]
def paragraph11 : List String := ["לא", "כדתניא", "וידברו", "אליו", "דברים", "הראוים", "לו", "אומרים", "לו", "אל", "תנהג", "בו", "מנהג", "שופכי", "דמים", "בשגגה", "בא", "מעשה", "לידו", "ר\"מ", "אומר", "הוא", "מדבר", "ע\"י", "עצמו", "שנאמר", "(דברים", "יט,", "ד)", "וזה", "דבר", "הרוצח", "אמרו", "לו", "הרבה", "שליחות", "עושה"]

def words : List String := paragraph10 ++ paragraph11
abbrev escortsSuffice (scholars : Nat) : Bool := decide (scholars ≥ 2)
abbrev killerPleads (meirView scholarsPresent : Bool) : Bool := meirView || !scholarsPresent

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 38).take 2 = ["ר\"מ", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 5).take 3 = ["שמא", "יהרגנו", "בדרך"]) ∧
    (escortsSuffice 2 = true ∧ escortsSuffice 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 40).take 2 = ["הוא", "מדבר"]) ∧
    (killerPleads true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.EscortsForTheFleeingKiller
