import VerifiedTalmud.Catalog
/-! 70b:12–13. The first flag marks meat of an animal rather than fowl, the second kosher meat. Fowl does not make him a stubborn and rebellious son. It implies that kosher meat makes him liable while carcasses do not; the Gemara answers that fowl only completes the measure. -/
namespace Talmud.FowlMeatAndTheRebelliousSon
open Catalog

def paragraph12 : List String := ["אכל", "נבילות", "וטריפות", "שקצים", "ורמשים:", "אמר", "רבא", "אכל", "בשר", "עוף", "אינו", "נעשה", "בן", "סורר", "ומורה"]
def paragraph13 : List String := ["והא", "אנן", "תנן", "אכל", "נבילות", "וטריפות", "שקצים", "ורמשים", "אינו", "נעשה", "בן", "סורר", "ומורה", "הא", "טהורין", "נעשה", "בן", "סורר", "ומורה", "כי", "תנן", "נמי", "מתני'", "להשלים:"]

def words : List String := paragraph12 ++ paragraph13
abbrev rebellious (beastMeat kosher : Bool) : Bool := beastMeat && kosher

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 6).take 1 = ["רבא"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 7).take 8 = ["אכל", "בשר", "עוף", "אינו", "נעשה", "בן", "סורר", "ומורה"]) ∧
    (rebellious false k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 28).take 6 = ["הא", "טהורין", "נעשה", "בן", "סורר", "ומורה"]) ∧
    (rebellious true true = true ∧ rebellious true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FowlMeatAndTheRebelliousSon
