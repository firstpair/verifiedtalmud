import VerifiedTalmud.Catalog
/-! 16a:1. Rabbi Yehoshua at 15b:13 credits the combined account when the holder alone supplies the adverse fact. Model only this ground for credit. The witnesses establish former ownership independently. Their evidence does not itself disprove the purchase. -/
namespace Talmud.VoluntaryDisclosureOfFormerOwnership
open Catalog

def words : List String := ["שהפה", "שאסר", "הוא", "הפה", "שהתיר", "ואם", "יש", "עדים", "שהיא", "של", "אביו", "והוא", "אומר", "לקחתיה", "הימנו", "אינו", "נאמן:"]

def context15bp13 : List String := ["ומודה", "רבי", "יהושע", "באומר", "לחבירו", "שדה", "זו", "של", "אביך", "היתה", "ולקחתיה", "הימנו", "שהוא", "נאמן"]
abbrev credited2003 (discloses purchase witnesses : Bool) := discloses && purchase && !witnesses
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((context15bp13.drop 1).take 2 = ["רבי", "יהושע"]) else
  false

theorem textualCase (d w : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 0).take 5 = ["שהפה", "שאסר", "הוא", "הפה", "שהתיר"]) ∧
    (credited2003 d true w ≠ credited2003 d false w ↔ d = true ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases w <;> decide

theorem consequence (d p : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 5).take 12 = ["ואם", "יש", "עדים", "שהיא", "של", "אביו", "והוא", "אומר", "לקחתיה", "הימנו", "אינו", "נאמן:"]) ∧
    (credited2003 d p false ≠ credited2003 d p true ↔ d = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases p <;> decide

end Talmud.VoluntaryDisclosureOfFormerOwnership
