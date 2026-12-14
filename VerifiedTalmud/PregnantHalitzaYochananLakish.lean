import VerifiedTalmud.Catalog
/-! 35b:6–7. The first flag takes Rabbi Yoḥanan’s view, the second says she miscarried. Rabbi Yoḥanan: she does not; Reish Lakish (ר״ל, the name here): she does. For Rabbi Yoḥanan both ḥalitza and levirate intercourse with a pregnant woman count; for Reish Lakish neither does. The second flag says the act is ḥalitza rather than intercourse; on both views the two acts share one status. -/
namespace Talmud.PregnantHalitzaYochananLakish
open Catalog

def paragraph6 : List String := ["גמ׳", "איתמר", "החולץ", "למעוברת", "והפילה", "רבי", "יוחנן", "אמר", "אינה", "צריכה", "חליצה", "מן", "האחין", "ר\"ל", "אמר", "צריכה", "חליצה", "מן", "האחין"]
def paragraph7 : List String := ["ר'", "יוחנן", "אמר", "א\"צ", "חליצה", "מן", "האחין", "חליצת", "מעוברת", "שמה", "חליצה", "וביאת", "מעוברת", "שמה", "ביאה", "ור\"ל", "אמר", "צריכה", "חליצה", "מן", "האחין", "חליצת", "מעוברת", "לא", "שמה", "חליצה", "וביאת", "מעוברת", "לא", "שמה", "ביאה"]

def words : List String := paragraph6 ++ paragraph7
abbrev needsHalitzaAgain (yochananView miscarried : Bool) : Bool := miscarried && !yochananView
abbrev pregnantActCounts (yochananView isHalitza : Bool) : Bool := yochananView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 4 = ["רבי", "יוחנן", "אמר", "אינה"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 13).take 3 = ["ר\"ל", "אמר", "צריכה"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 5).take 8 = ["רבי", "יוחנן", "אמר", "אינה", "צריכה", "חליצה", "מן", "האחין"]) ∧
    (needsHalitzaAgain true true = false ∧ needsHalitzaAgain false true = true ∧ needsHalitzaAgain v false = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 26).take 8 = ["חליצת", "מעוברת", "שמה", "חליצה", "וביאת", "מעוברת", "שמה", "ביאה"]) ∧
    (pregnantActCounts true h = true ∧ pregnantActCounts false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.PregnantHalitzaYochananLakish
