import VerifiedTalmud.Catalog
/-! 61a:2–3. In Rav Huna’s discussion of household custom, model higher standing with a larger rank. The rule that she rises with him but does not fall below her own standard improves her rank precisely when his exceeds hers. On an ordered scale, the maximum is the least rank that preserves her original standing while giving her the benefit of his. The ranks describe the argument and do not assign values to individuals. -/
namespace Talmud.HunaAndTheHigherHouseholdStandard
open Catalog

def paragraph2 : List String := ["אמר", "רב", "הונא", "בדק", "לן", "רב", "הונא", "בר", "חיננא", "היא", "אומרת", "להניק", "והוא", "אומר", "שלא", "להניק", "שומעין", "לה", "צערא", "דידה", "הוא", "הוא", "אומר", "להניק", "והיא", "אומרת", "שלא", "להניק", "מהו", "כל", "היכא", "דלאו", "אורחה", "שומעין", "לה", "היא", "אורחה", "והוא", "לאו", "אורחיה", "מאי", "בתר", "דידיה", "אזלינן", "או", "בתר", "דידה", "אזלינן"]
def paragraph3 : List String := ["ופשיטנא", "ליה", "מהא", "עולה", "עמו", "ואינה", "יורדת", "עמו", "אמר", "רב", "הונא", "מאי", "קראה", "(בראשית", "כ,", "ג)", "והיא", "בעולת", "בעל", "בעלייתו", "של", "בעל", "ולא", "בירידתו", "של", "בעל", "ר'", "אלעזר", "אמר", "מהכא", "(בראשית", "ג,", "כ)", "כי", "היא", "היתה", "אם", "כל", "חי", "לחיים", "ניתנה", "ולא", "לצער", "ניתנה:"]

def words : List String := paragraph2 ++ paragraph3
def standing (hers his : Nat) := max hers his

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 1).take 2 = ["רב", "הונא"]) else
  if p = «rav-huna-b-chinana» then decide ((words.drop 5).take 4 = ["רב", "הונא", "בר", "חיננא"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 75).take 1 = ["אלעזר"]) else
  false

theorem textualCase (hers his : Nat) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-huna-b-chinana» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 35).take 6 = ["היא", "אורחה", "והוא", "לאו", "אורחיה", "מאי"] ∧
     (words.drop 51).take 5 = ["עולה", "עמו", "ואינה", "יורדת", "עמו"]) ∧
    (hers < standing hers his ↔ hers < his) := by
  refine ⟨by decide, ?_⟩
  unfold standing
  omega

theorem consequence (a b c : Nat) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-huna-b-chinana» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 67).take 7 = ["בעלייתו", "של", "בעל", "ולא", "בירידתו", "של", "בעל"] ∧
     (words.drop 87).take 5 = ["לחיים", "ניתנה", "ולא", "לצער", "ניתנה:"]) ∧
    (standing a b ≤ c ↔ a ≤ c ∧ b ≤ c) := by
  refine ⟨by decide, ?_⟩
  unfold standing
  omega

end Talmud.HunaAndTheHigherHouseholdStandard
