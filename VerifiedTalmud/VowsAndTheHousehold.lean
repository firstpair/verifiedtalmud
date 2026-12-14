import VerifiedTalmud.Catalog
/-! 32b:2. A true flag stands for the death of a wife, a false one for the death of young children. The flags record that a vow was made and whether it was paid. The verse’s “work of your hands” is read as sons and daughters. -/
namespace Talmud.VowsAndTheHousehold
open Catalog

def words : List String := ["תניא", "רבי", "נתן", "אומר", "בעון", "נדרים", "מתה", "אשה", "של", "אדם", "שנאמר", "(משלי", "כב,", "כז)", "אם", "אין", "לך", "לשלם", "למה", "יקח", "משכבך", "מתחתיך", "רבי", "אומר", "בעון", "נדרים", "בנים", "מתים", "כשהן", "קטנים", "שנאמר", "(קהלת", "ה,", "ה)", "אל", "תתן", "את", "פיך", "לחטיא", "את", "בשרך", "ואל", "תאמר", "לפני", "המלאך", "כי", "שגגה", "היא", "למה", "יקצוף", "האלהים", "על", "קולך", "וחבל", "את", "מעשה", "ידיך", "איזה", "הן", "מעשה", "ידיו", "של", "אדם", "הוי", "אומר", "בניו", "ובנותיו", "של", "אדם"]

def holds (wifeDies : Bool) : Person := if wifeDies then «rabbi-natan-habavli» else «rabi»
abbrev childrenAtRisk (vowed paid : Bool) := vowed && !paid

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 1).take 3 = ["רבי", "נתן", "אומר"]) else
  if p = «rabi» then decide ((words.drop 22).take 3 = ["רבי", "אומר", "בעון"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 4).take 6 = ["בעון", "נדרים", "מתה", "אשה", "של", "אדם"]) ∧
    (holds true = «rabbi-natan-habavli» ∧ holds false = «rabi») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 24).take 6 = ["בעון", "נדרים", "בנים", "מתים", "כשהן", "קטנים"]) ∧
    (childrenAtRisk true p = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.VowsAndTheHousehold
