import VerifiedTalmud.Catalog
/-! 64b:6. Treat the refusal as relevant only if the case is ordinary and the stated reason is a substantive ruling. Use the Gemara’s characterization of the remark independently of the personal circumstance it reports. -/
namespace Talmud.AbbaBarZavdasDeflection
open Catalog

def words : List String := ["איני", "והא", "אמרו", "ליה", "רבנן", "לר'", "אבא", "בר", "זבדא", "נסיב", "איתתא", "ואוליד", "בני", "ואמר", "להו", "אי", "זכאי", "הוו", "לי", "מקמייתא", "התם", "דחוי", "קא", "מדחי", "להו", "לרבנן", "דר'", "אבא", "בר", "זבדא", "איעקר", "מפרקיה", "דרב", "הונא"]

abbrev objection (ordinary substantive refused : Bool) := ordinary = true ∧ substantive = true ∧ refused = true

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-zavida» then decide ((words.drop 5).take 4 = ["לר'", "אבא", "בר", "זבדא"]) else
  if p = «rav-huna» then decide ((words.drop 32).take 2 = ["דרב", "הונא"]) else
  false

theorem textualCase (o s : Bool) :
    (inPassage «rebbi-abba-b-zavida» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 9).take 4 = ["נסיב", "איתתא", "ואוליד", "בני"] ∧
     (words.drop 15).take 5 = ["אי", "זכאי", "הוו", "לי", "מקמייתא"]) ∧
    (objection o s true ↔ o = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases s <;> decide

theorem consequence (o r : Bool) :
    (inPassage «rebbi-abba-b-zavida» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 21).take 5 = ["דחוי", "קא", "מדחי", "להו", "לרבנן"] ∧
     (words.drop 30).take 4 = ["איעקר", "מפרקיה", "דרב", "הונא"]) ∧
    (¬ objection o false r) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases r <;> decide

end Talmud.AbbaBarZavdasDeflection
