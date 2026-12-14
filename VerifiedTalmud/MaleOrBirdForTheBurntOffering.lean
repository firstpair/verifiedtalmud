import VerifiedTalmud.Catalog
/-! 20a:12. The first flag marks a lamb, the second a dove or pigeon, the third the view of Rabbi Elazar ben Azarya. On the first tanna’s view only a lamb fulfills the vow. The flags are as above. He allows a turtledove or a young pigeon as well; the Gemara says Rabbi Shimon follows him, so a bird burnt offering exists for the vow. Rabbi Shimon is written only as an abbreviation and is not named here. -/
namespace Talmud.MaleOrBirdForTheBurntOffering
open Catalog

def words : List String := ["ר\"ש", "סבר", "לה", "כר'", "אלעזר", "בן", "עזריה", "דתנן", "הרי", "עלי", "עולה", "יביא", "כבש", "ר\"א", "בן", "עזריה", "אומר", "או", "תור", "או", "בני", "יונה"]

abbrev fulfillsVow (lamb bird elazarView : Bool) := lamb || (bird && elazarView)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 4).take 4 = ["אלעזר", "בן", "עזריה", "דתנן"]) else
  false

theorem textualCase (b e : Bool) :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 8).take 5 = ["הרי", "עלי", "עולה", "יביא", "כבש"]) ∧
    (fulfillsVow true b e = true ∧ fulfillsVow false true false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 16).take 6 = ["אומר", "או", "תור", "או", "בני", "יונה"]) ∧
    (fulfillsVow false true true = true ∧ fulfillsVow false false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.MaleOrBirdForTheBurntOffering
