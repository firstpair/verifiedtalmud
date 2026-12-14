import VerifiedTalmud.Catalog
/-! 15a:7–8. The first flag says the vow binds by Torah law, the second that “he shall not profane” applies by rabbinic law. Sleep has no substance, so the vow does not bind, but rabbinic law still forbids him. The first flag says they have such a custom, the second that it is done in their presence. Where both hold, it is forbidden. -/
namespace Talmud.ProfaningOnesWordByRabbinicLaw
open Catalog

def paragraph7 : List String := ["רבינא", "אמר", "לעולם", "כדקתני", "ומאי", "בל", "יחל", "מדרבנן"]
def paragraph8 : List String := ["ומי", "איכא", "בל", "יחל", "מדרבנן", "אִין", "והתניא", "דברים", "המותרין", "ואחרים", "נהגו", "בהן", "איסור", "אי", "אתה", "רשאי", "להתירן", "בפניהם", "שנאמר", "לא", "יחל", "דברו"]

def words : List String := paragraph7 ++ paragraph8
abbrev forbiddenToSleep (vowBinding rabbinicProfane : Bool) := vowBinding || rabbinicProfane
abbrev mayPermitBefore (othersCustom present : Bool) := !(othersCustom && present)

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 0).take 3 = ["רבינא", "אמר", "לעולם"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 4).take 4 = ["ומאי", "בל", "יחל", "מדרבנן"]) ∧
    (forbiddenToSleep v true = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (p : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 21).take 5 = ["אי", "אתה", "רשאי", "להתירן", "בפניהם"]) ∧
    (mayPermitBefore true p = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ProfaningOnesWordByRabbinicLaw
