import VerifiedTalmud.Catalog
/-! 2a:10–11. Rabbi Eliezer and the Rabbis differ only over the warning and the seclusion; for the defilement itself a single witness is believed. The flag marks testimony about defilement. Rabbi Eliezer of this mishna (Sota 1:1, abbreviated ר"א) is Rabbi Eliezer ben Hyrcanus, as the English also reads. If one witness says he saw that she was defiled, she does not drink: his word decides the defilement. -/
namespace Talmud.OneWitnessForDefilement
open Catalog

def paragraph10 : List String := ["ר\"א", "אומר", "מקנא", "לה", "על", "פי", "שנים", "וכו'", "עד", "כאן", "לא", "פליגי", "אלא", "בקינוי", "וסתירה", "אבל", "בטומאה", "עד", "אחד", "מהימן"]
def paragraph11 : List String := ["ותנן", "נמי", "עד", "אחד", "אומר", "אני", "ראיתי", "שניטמאת", "לא", "היתה", "שותה"]

def words : List String := paragraph10 ++ paragraph11
abbrev believed (witnesses : Nat) (aboutDefilement : Bool) : Bool := 2 ≤ witnesses || (aboutDefilement && 1 ≤ witnesses)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 0).take 2 = ["ר\"א", "אומר"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 20 = ["ר\"א", "אומר", "מקנא", "לה", "על", "פי", "שנים", "וכו'", "עד", "כאן", "לא", "פליגי", "אלא", "בקינוי", "וסתירה", "אבל", "בטומאה", "עד", "אחד", "מהימן"]) ∧
    (believed 1 d = d ∧ believed 2 d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 20).take 11 = ["ותנן", "נמי", "עד", "אחד", "אומר", "אני", "ראיתי", "שניטמאת", "לא", "היתה", "שותה"]) ∧
    (believed 1 true = true ∧ believed 0 d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.OneWitnessForDefilement
