import VerifiedTalmud.Catalog
/-! 75a:10–11. The first flag marks one of the five foods the verse lists, the second the first opinion. Rabbi Ami and Rabbi Asi dispute: one says every taste was in the manna except these five; the other says these five were tasted but without their substance. The verse does not say which Sage held which view. The first flag marks roundness, the second whiteness. Rabbi Asi reads “like coriander seed, white” as round like a gida and white like a pearl, so both features hold together. -/
namespace Talmud.MannaTasteAndShape
open Catalog

def paragraph10 : List String := ["(במדבר", "יא,", "ה)", "את", "הקשואים", "ואת", "האבטיחים", "רבי", "אמי", "ורבי", "אסי", "חד", "אמר", "טעם", "כל", "המינין", "טעמו", "במן", "טעם", "חמשת", "המינין", "הללו", "לא", "טעמו", "בו", "וחד", "אמר", "טעם", "כל", "המינין", "טעמו", "טעמן", "וממשן", "והללו", "טעמן", "ולא", "ממשן"]
def paragraph11 : List String := ["(שמות", "טז,", "לא)", "(והמן)", "כזרע", "גד", "לבן", "(וטעמו)", "אמר", "ר'", "אסי", "עגול", "כגידא", "ולבן", "כמרגלית", "(תניא", "נמי", "הכי)", "גד", "שדומה", "לזרע", "פשתן", "בגבעולין"]

def words : List String := paragraph10 ++ paragraph11
abbrev tastedInManna (fiveKinds firstOpinion : Bool) := !(fiveKinds && firstOpinion)
abbrev mannaLooks (round white : Bool) := round && white

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 7).take 2 = ["רבי", "אמי"]) else
  if p = «rabbi-assi» then decide ((words.drop 9).take 2 = ["ורבי", "אסי"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 13).take 5 = ["טעם", "כל", "המינין", "טעמו", "במן"]) ∧
    (tastedInManna true true = false ∧ tastedInManna true false = true ∧ tastedInManna false o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (r w : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 48).take 4 = ["עגול", "כגידא", "ולבן", "כמרגלית"]) ∧
    (mannaLooks true true = true ∧ mannaLooks r false = false ∧ mannaLooks false w = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases w <;> decide

end Talmud.MannaTasteAndShape
