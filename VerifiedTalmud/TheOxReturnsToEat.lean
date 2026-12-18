import VerifiedTalmud.Catalog
/-! 5a:7. At 5a:6 the grain grew in eleven days instead of six months. Count days from sowing. The ox eats if the shoots have grown by the time it returns. Growth persists once it has occurred. -/
namespace Talmud.TheOxReturnsToEat
open Catalog

def words : List String := ["ועל", "אותו", "הדור", "הוא", "אומר", "(תהלים", "קכו,", "ה)", "הזורעים", "בדמעה", "ברנה", "יקצרו", "הלך", "ילך", "ובכה", "נושא", "משך", "הזרע", "וגו'", "מאי", "הלך", "ילך", "ובכה", "נושא", "משך", "וגו'", "א\"ר", "יהודה", "שור", "כשהוא", "חורש", "הולך", "ובוכה", "ובחזירתו", "אוכל", "חזיז", "מן", "התלם", "וזהו", "בא", "יבא", "ברנה"]

abbrev eats2170 (growthDays returnDays : Nat) := growthDays ≤ returnDays

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 26).take 2 = ["א\"ר", "יהודה"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 26).take 12 = ["א\"ר", "יהודה", "שור", "כשהוא", "חורש", "הולך", "ובוכה", "ובחזירתו", "אוכל", "חזיז", "מן", "התלם"]) ∧
    ((eats2170 11 d ∧ ¬ eats2170 180 d) ↔ 11 ≤ d ∧ d < 180) := by
  refine ⟨by decide, ?_⟩
  unfold eats2170
  omega

theorem consequence (g p k : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 33).take 9 = ["ובחזירתו", "אוכל", "חזיז", "מן", "התלם", "וזהו", "בא", "יבא", "ברנה"]) ∧
    (eats2170 g p → eats2170 g (p + k)) := by
  refine ⟨by decide, ?_⟩
  unfold eats2170
  omega

end Talmud.TheOxReturnsToEat
