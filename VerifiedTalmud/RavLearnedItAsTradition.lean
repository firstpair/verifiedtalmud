import VerifiedTalmud.Catalog
/-! 38b:7. The first flag says the Sages taught the ruling, the second that they agree with it. They may teach it without holding it. The function gives who learned it as a received tradition: Rav. -/
namespace Talmud.RavLearnedItAsTradition
open Catalog

def words : List String := ["רבנן", "נמי", "תנו", "לה", "ולא", "סברי", "לה", "רב", "גמרא", "גמיר", "לה"]

abbrev holds (taught agrees : Bool) : Bool := taught && agrees
abbrev tradition (received : Bool) : Option Person := if received then some «rav» else none

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 7).take 1 = ["רב"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 0).take 7 = ["רבנן", "נמי", "תנו", "לה", "ולא", "סברי", "לה"]) ∧
    (holds true a = a ∧ holds false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     (words.drop 7).take 4 = ["רב", "גמרא", "גמיר", "לה"]) ∧
    (tradition true = some «rav» ∧ tradition false = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavLearnedItAsTradition
