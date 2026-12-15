import VerifiedTalmud.Catalog
/-! 114b:8–10. First flag: the item was taken by robbery rather than stealthy theft; second: the view of Rabbi Shimon, who holds that the owner despairs even of stolen items. Consecration takes effect only after the owner despairs. The same flags. For the Rabbis the thief’s case fails; Rabbi Shimon (in the Gemara’s first reading) would seem to allow only the robber. If Rebbi holds a thief is like a robber per Rabbi Shimon, both work. -/
namespace Talmud.ConsecrationsOfTheThief
open Catalog

def paragraph8 : List String := ["ת\"ש", "הגנב", "והגזלן", "והאנס", "הקדשן", "הקדש", "ותרומתן", "תרומה", "ומעשרותן", "מעשר"]
def paragraph9 : List String := ["מני", "אי", "רבנן", "קשיא", "גזלן", "אי", "ר\"ש", "קשיא", "גנב"]
def paragraph10 : List String := ["אי", "אמרת", "בשלמא", "גנב", "כגזלן", "דר\"ש", "קאמר", "משום", "הכי", "קני", "אלא", "אי", "אמרת", "גנב", "כגזלן", "דרבנן", "הא", "מני"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev ownerDespairs (robbery shimonView : Bool) : Bool := robbery || shimonView

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 16).take 1 = ["ר\"ש"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 1).take 5 = ["הגנב", "והגזלן", "והאנס", "הקדשן", "הקדש"]) ∧
    (ownerDespairs true s = true ∧ ownerDespairs false true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (r : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 15).take 4 = ["אי", "ר\"ש", "קשיא", "גנב"]) ∧
    (ownerDespairs false false = false ∧ ownerDespairs false true = true ∧ ownerDespairs r true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ConsecrationsOfTheThief
