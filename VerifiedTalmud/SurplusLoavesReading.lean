import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SurplusLoavesReading
open Catalog

/- SOURCE: Menachot 98a:15–19.
MODELING: Use two stacks and Rabbi's stated exceptional treatment of two sevens. Ignored means disregarding one top loaf in each, allowed here only for sevens. Adjacency records the explanation of the incense requirement. The report direction between Rav Hisda and Rav Hamnuna is uncertain. -/

def fits (p : Person) (leftCount : Nat) (rightCount : Nat) (ignored : Prop) (adjacent : Prop) := p=rabi ∧ adjacent ∧ ((¬ignored ∧ leftCount=6 ∧ rightCount=6) ∨ (ignored ∧ leftCount=7 ∧ rightCount=7))

def totalTest (leftCount : Nat) (rightCount : Nat) := leftCount+rightCount=12

def attribution19 : List String := ["אמר", "ליה", "רב", "חסדא", "לרב", "המנונא", "ואמרי", "לה", "רב", "המנונא", "לרב", "חסדא", "רבי", "לטעמיה", "דאמר", "על", "בסמוך", "דתניא", "רבי", "אומר", "ונתת", "על", "המערכת", "לבונה", "זכה", "על", "בסמוך", "אתה", "אומר", "על", "בסמוך", "או", "אינו", "אלא", "על", "ממש", "כשהוא", "אומר", "(שמות", "מ,", "ג)", "וסכות", "על", "הארון", "את", "הפרוכת", "הוי", "אומר", "על", "בסמוך:"]

def participant (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((attribution19.drop 2).take 2 = ["רב", "חסדא"]) else
  if p = «rav-hamnuna-unspecified-bavli» then decide ((attribution19.drop 8).take 2 = ["רב", "המנונא"]) else
  false

theorem unevenArrangement (leftCount : Nat) (rightCount : Nat) (ignored : Prop) (adjacent : Prop) : (participant «rav-chisda» = true ∧
     participant «rav-hamnuna-unspecified-bavli» = true) ∧
    (totalTest leftCount rightCount → adjacent → (fits rabi leftCount rightCount ignored adjacent ↔ leftCount=rightCount ∧ ¬ignored)) := by
  refine ⟨by decide, ?_⟩
  unfold fits totalTest at *
  grind

theorem uniqueSurplus (leftCount : Nat) (rightCount : Nat) (ignored : Prop) (adjacent : Prop) : (participant «rav-chisda» = true ∧
     participant «rav-hamnuna-unspecified-bavli» = true) ∧
    (fits rabi leftCount rightCount ignored adjacent → (12<leftCount+rightCount ↔ ignored ∧ leftCount+rightCount=14 ∧ leftCount=rightCount)) := by
  refine ⟨by decide, ?_⟩
  unfold fits at *
  grind

end Talmud.SurplusLoavesReading
