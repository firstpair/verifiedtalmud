import VerifiedTalmud.Catalog
/-! 51b:2–3. The first flag marks a stated punishment, the second a stated warning; punishment requires both, and the warning comes from “lest you offer.” “Take heed,” “lest” and “do not,” in a command, mark a negative commandment. Plain Rabbi Avin is taken as rabbi-avin-(ravin) and Rabbi Ila as rabbi-ila-jerusalem. -/
namespace Talmud.WarningForOfferingOutside
open Catalog

def paragraph2 : List String := ["שהרי", "עונשן", "אמור", "שנאמר", "(ויקרא", "יז,", "ד)", "ואל", "פתח", "אהל", "מועד", "לא", "הביאו", "וגו'", "עונש", "שמענו", "אזהרה", "מנין", "ת\"ל", "(דברים", "יב,", "יג)", "פן", "תעלה", "עולותיך"]
def paragraph3 : List String := ["וכדר'", "אבין", "א\"ר", "אילא", "דאמר", "ר'", "אבין", "א\"ר", "אילא", "כל", "מקום", "שנאמר", "השמר", "ופן", "ואל", "אינו", "אלא", "בלא", "תעשה"]

def words : List String := paragraph2 ++ paragraph3
abbrev complete (punishment warning : Bool) := punishment && warning
def marksProhibition (w : String) (inCommand : Bool) : Bool := inCommand && (w == "השמר" || w == "פן" || w == "אל")

def inPassage (p : Person) : Bool :=
  if p = «rabbi-avin-(ravin)» then decide ((words.drop 26).take 2 = ["אבין", "א\"ר"]) else
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 33).take 2 = ["אילא", "כל"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 14).take 4 = ["עונש", "שמענו", "אזהרה", "מנין"]) ∧
    (complete true false = false ∧ complete true true = true ∧ complete false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 34).take 10 = ["כל", "מקום", "שנאמר", "השמר", "ופן", "ואל", "אינו", "אלא", "בלא", "תעשה"]) ∧
    (marksProhibition "השמר" true = true ∧ marksProhibition "פן" true = true ∧ marksProhibition "אל" true = true ∧ marksProhibition "עשה" true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WarningForOfferingOutside
