import VerifiedTalmud.Catalog
/-! 43b:19–20. The first flag says the dust becomes fertilizer, the second that it was scattered to the wind or sea. The dust still becomes fertilizer, so a Jew benefits from the idol wherever it is scattered. He cites the golden calf, which Moses ground and scattered. On his view the idol is disposed of only when it is ground and also scattered or cast into the sea. -/
namespace Talmud.GrindingTheIdolToTheWind
open Catalog

def paragraph19 : List String := ["מתני׳", "רבי", "יוסי", "אומר", "שוחק", "וזורה", "לרוח", "או", "מטיל", "לים", "אמרו", "לו", "אף", "הוא", "נעשה", "זבל", "שנאמר", "(דברים", "יג,", "יח)", "לא", "ידבק", "בידך", "מאומה", "מן", "החרם:"]
def paragraph20 : List String := ["גמ׳", "תניא", "אמר", "להם", "רבי", "יוסי", "והלא", "כבר", "נאמר", "(דברים", "ט,", "כא)", "ואת", "חטאתכם"]

def words : List String := paragraph19 ++ paragraph20
abbrev disposal (sage : Person) (grind scatter : Bool) : Bool := decide (sage = «rabbi-yose-b-chalafta») && grind && scatter
abbrev benefits (becomesFertilizer scattered : Bool) : Bool := becomesFertilizer

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 1).take 3 = ["רבי", "יוסי", "אומר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 12).take 4 = ["אף", "הוא", "נעשה", "זבל"]) ∧
    (benefits true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 28).take 7 = ["אמר", "להם", "רבי", "יוסי", "והלא", "כבר", "נאמר"]) ∧
    (disposal «rabbi-yose-b-chalafta» true true = true ∧ disposal «rabbi-yose-b-chalafta» true false = false ∧ disposal «rabbi-yose-b-chalafta» false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GrindingTheIdolToTheWind
