import VerifiedTalmud.Catalog
/-! 55b:3–4. He may, unless he said “things that grow from the soil”. The flags: a vow on produce of the land; the food grows from the ground; the vow covers all that grows from the soil. They grow from the ground but draw nourishment from the air. The flags as above. -/
namespace Talmud.MushroomsDrawFromTheAir
open Catalog

def paragraph3 : List String := ["הנודר", "מן", "פירות", "הארץ", "אסור", "בכל", "פירות", "הארץ", "ומותר", "בכמהין", "ופטריות", "ואם", "אמר", "גידולי", "קרקע", "עלי", "אסור", "בכולן"]
def paragraph4 : List String := ["ורמינהי", "על", "דבר", "שאין", "גידולו", "מן", "הארץ", "אומר", "שהכל", "נהיה", "בדברו", "ותניא", "על", "המלח", "ועל", "הזמית", "ועל", "כמהין", "ופטריות", "אומר", "שהכל", "נהיה", "בדברו", "אמר", "אביי", "מירבא", "רבו", "מארעא", "מינק", "מאוירא", "ינקי", "ולא", "מארעא", "והא", "קתני", "על", "דבר", "שאין", "גידולו", "מן", "הארץ", "תני", "על", "דבר", "שאין", "יונק", "מן", "הארץ:"]

def words : List String := paragraph3 ++ paragraph4
abbrev forbiddenByVow (landProduceVow growsFromGround anyGrowth : Bool) : Bool := anyGrowth || (landProduceVow && growsFromGround)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 41).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (v g : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 8).take 3 = ["ומותר", "בכמהין", "ופטריות"]) ∧
    (forbiddenByVow true false false = false ∧ forbiddenByVow v g true = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases g <;> decide

theorem consequence (g : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 46).take 5 = ["מינק", "מאוירא", "ינקי", "ולא", "מארעא"]) ∧
    (forbiddenByVow true true false = true ∧ forbiddenByVow false g false = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.MushroomsDrawFromTheAir
