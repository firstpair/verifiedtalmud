import VerifiedTalmud.Catalog
/-! 29b:4. For the two listed foods distinguish eating from other benefit. Rabbi Meir includes both uses. The Rabbis retain the eating prohibition while rejecting the extension to other benefit. -/
namespace Talmud.MeirOnBenefitFromStewAndCheese
open Catalog

def words : List String := ["המורייס", "וגבינת", "בית", "אונייקי", "של", "עובדי", "כוכבים", "אסורין", "ואיסורן", "איסור", "הנאה", "דברי", "ר'", "מאיר", "וחכ\"א", "אין", "איסורן", "איסור", "הנאה"]

abbrev barred464 (meir eating : Bool) := eating || meir

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 13).take 1 = ["מאיר"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 7).take 7 = ["אסורין", "ואיסורן", "איסור", "הנאה", "דברי", "ר'", "מאיר"]) ∧
    (barred464 true e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 14).take 5 = ["וחכ\"א", "אין", "איסורן", "איסור", "הנאה"]) ∧
    (barred464 true e ≠ barred464 false e ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.MeirOnBenefitFromStewAndCheese
