import VerifiedTalmud.Catalog
/-! 47b:1–2. The first flag marks Rabbi Akiva’s view, the second sprinkled blood. Before sprinkling, Rabbi Eliezer holds there is no misuse of them. Rabbi Akiva holds misuse applies to them even before the sprinkling. -/
namespace Talmud.LesserOfferingPortionsBeforeSprinkling
open Catalog

def paragraph1 : List String := ["דתנן", "אימורי", "קדשים", "קלים", "שיצאו", "לפני", "זריקת", "דמים", "ר'", "אליעזר", "אומר", "אין", "מועלין", "בהן", "ואין", "חייבין", "עליהן", "משום", "פיגול", "ונותר", "וטמא"]
def paragraph2 : List String := ["ר\"ע", "אומר", "מועלין", "בהן", "וחייבין", "עליהן", "משום", "פיגול", "ונותר", "וטמא"]

def words : List String := paragraph1 ++ paragraph2
abbrev misuseApplies (akivaView sprinkled : Bool) : Bool := akivaView || sprinkled

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 8).take 2 = ["ר'", "אליעזר"]) else
  if p = «rabbi-akiva» then decide ((words.drop 21).take 1 = ["ר\"ע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 8).take 6 = ["ר'", "אליעזר", "אומר", "אין", "מועלין", "בהן"]) ∧
    (misuseApplies false false = false ∧ misuseApplies false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 21).take 4 = ["ר\"ע", "אומר", "מועלין", "בהן"]) ∧
    (misuseApplies true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.LesserOfferingPortionsBeforeSprinkling
