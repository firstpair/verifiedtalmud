import VerifiedTalmud.Catalog
/-! 22b:5–6. The first flag marks excision for an intentional act, the second a sin offering for an unwitting one. Only such a transgression brings a suspended guilt offering for a doubt; misuse of sacred property has no excision. The first flag marks Rebbi’s view, the second an intentional act. Rebbi says death at the hand of Heaven; the Sages say a mere prohibition. Either way there is no excision. -/
namespace Talmud.ExcisionSinOfferingAndSuspendedGuilt
open Catalog

def paragraph5 : List String := ["מה", "להלן", "דבר", "שחייבין", "על", "זדונו", "כרת", "ועל", "שגגתו", "חטאת", "ועל", "ספיקו", "אשם", "תלוי", "אף", "כל", "שחייבין", "על", "זדונו", "כרת", "ועל", "ספקו", "חטאת", "ועל", "שגגתו", "אשם", "תלוי"]
def paragraph6 : List String := ["לאפוקי", "מעילה", "דאין", "חייבין", "על", "זדונו", "כרת", "דתניא", "הזיד", "במעילה", "רבי", "אומר", "במיתה", "וחכמים", "אומרים", "באזהרה"]

def words : List String := paragraph5 ++ paragraph6
abbrev suspendedGuiltApplies (excisionForIntent sinOfferingForError : Bool) := excisionForIntent && sinOfferingForError
abbrev deathForMisuse (rebbiView intentional : Bool) := rebbiView && intentional

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 37).take 3 = ["רבי", "אומר", "במיתה"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 10).take 4 = ["ועל", "ספיקו", "אשם", "תלוי"]) ∧
    (suspendedGuiltApplies true true = true ∧ suspendedGuiltApplies false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 37).take 3 = ["רבי", "אומר", "במיתה"]) ∧
    (deathForMisuse true true = true ∧ deathForMisuse r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ExcisionSinOfferingAndSuspendedGuilt
