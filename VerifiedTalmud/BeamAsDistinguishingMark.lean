import VerifiedTalmud.Catalog
/-! 3a:8. It serves as a distinguishing mark. Rav Naḥman bar Yitzḥak reconciles the baraitot without the statement of Rav. It is only a mnemonic sign. -/
namespace Talmud.BeamAsDistinguishingMark
open Catalog

def words : List String := ["רב", "נחמן", "בר", "יצחק", "אמר", "בלא", "רב", "מתנייתא", "אהדדי", "לא", "קשיין", "לרבנן", "קורה", "טעמא", "מאי", "משום", "היכרא", "והאי", "דקתני", "יתר", "מפתחו", "של", "היכל", "סימנא", "בעלמא"]

abbrev beamWorks (noticeable : Bool) := noticeable
abbrev bindingMeasure (mereSign : Bool) := !mereSign

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 0).take 5 = ["רב", "נחמן", "בר", "יצחק", "אמר"]) else
  if p = «rav» then decide ((words.drop 5).take 2 = ["בלא", "רב"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav» = true ∧
     (words.drop 12).take 5 = ["קורה", "טעמא", "מאי", "משום", "היכרא"]) ∧
    (beamWorks n = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav» = true ∧
     (words.drop 23).take 2 = ["סימנא", "בעלמא"]) ∧
    (bindingMeasure m = false ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.BeamAsDistinguishingMark
