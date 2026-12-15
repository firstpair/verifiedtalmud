import VerifiedTalmud.Catalog
/-! 8a:1–2. The flags mark a handful removed inside the Sanctuary and the precedent of the bowls of frankincense of the shewbread. It is valid on that precedent. The flags mark a source that is a meal offering and a target that is a meal offering. He derives meal offering from meal offering, but not from blood. -/
namespace Talmud.ElazarDerivesMealOfferingFromMealOffering
open Catalog

def paragraph1 : List String := ["ואם", "איתא", "לילף", "מדם", "וכי", "תימא", "רבי", "אלעזר", "מילתא", "ממילתא", "לא", "גמר", "והא", "אמר", "ר'", "אלעזר", "מנחה", "שקמצה", "בהיכל", "כשרה", "שכן", "מצינו", "בסילוק", "בזיכין"]
def paragraph2 : List String := ["מנחה", "ממנחה", "יליף", "מנחה", "מדם", "לא", "יליף"]

def words : List String := paragraph1 ++ paragraph2
abbrev validInSanctuary (handfulInSanctuary precedentShewbread : Bool) : Bool := handfulInSanctuary && precedentShewbread
abbrev derives (sourceIsMealOffering targetIsMealOffering : Bool) : Bool := sourceIsMealOffering && targetIsMealOffering

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 7).take 1 = ["אלעזר"]) else
  false

theorem textualCase (h p : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 16).take 4 = ["מנחה", "שקמצה", "בהיכל", "כשרה"]) ∧
    (validInSanctuary h p = true ↔ h = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases p <;> decide

theorem consequence (s t : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 24).take 7 = ["מנחה", "ממנחה", "יליף", "מנחה", "מדם", "לא", "יליף"]) ∧
    (derives s t = true ↔ s = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

end Talmud.ElazarDerivesMealOfferingFromMealOffering
