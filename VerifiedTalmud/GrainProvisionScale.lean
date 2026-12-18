import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.GrainProvisionScale
open Catalog

/- SOURCE: Ketubot 64b:3.
MODELING: Use the quoted minimum alternatives in kav for a fixed number of portions. The barley schedule is reported with Rabbi Yose's qualification about Rabbi Ishmael and locality. -/

def wheatFloor (portions : Nat) (wheat : Nat) := 2*portions≤wheat

def barleyFloor (p : Person) (portions : Nat) (barley : Nat) := p=«rabbi-yose-b-chalafta» ∧ 4*portions≤barley

def attribution3 : List String := ["מתני׳", "המשרה", "את", "אשתו", "על", "ידי", "שליש", "לא", "יפחות", "לה", "משני", "קבין", "חטין", "או", "מארבעה", "קבין", "שעורין", "אמר", "רבי", "יוסי", "לא", "פסק", "לה", "שעורין", "אלא", "ר'", "ישמעאל", "שהיה", "סמוך", "לאדום", "ונותן", "לה", "חצי", "קב", "קיטנית", "וחצי", "לוג", "שמן", "וקב", "גרוגרות", "או", "מנה", "דבילה", "ואם", "אין", "לו", "פוסק", "לעומתן", "פירות", "ממקום", "אחר"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((attribution3.drop 25).take 2 = ["ר'", "ישמעאל"]) else
  false

theorem equivalentScaledStocks (portions : Nat) (wheat : Nat) : (participant «rabbi-yishmael-b-elisha» = true) ∧
    (barleyFloor «rabbi-yose-b-chalafta» portions (2*wheat) ↔ wheatFloor portions wheat) := by
  refine ⟨by decide, ?_⟩
  unfold wheatFloor barleyFloor at *
  grind

theorem equalStocks (portions : Nat) (wheat : Nat) (barley : Nat) : (participant «rabbi-yishmael-b-elisha» = true) ∧
    (wheat=barley → (wheatFloor portions wheat ∧ ¬barleyFloor «rabbi-yose-b-chalafta» portions barley ↔ 2*portions≤wheat ∧ wheat<4*portions)) := by
  refine ⟨by decide, ?_⟩
  unfold wheatFloor barleyFloor at *
  grind

end Talmud.GrainProvisionScale
