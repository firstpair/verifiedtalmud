import VerifiedTalmud.Catalog
/-! 71b:12–13. The belt has no specified gold and is the accepted comparison for the pomegranates. Twenty-four strands divided across three kinds give eight each. The second field tracks the restricted instruction. It singles out the breastplate and does not transfer its count to the pomegranates. -/
namespace Talmud.TheBeltAndTheBreastplate
open Catalog

def paragraph12 : List String := ["אלא", "דנין", "מאבנט", "ודנין", "בגד", "ודבר", "שלא", "נאמר", "בו", "זהב", "מבגד", "ודבר", "שלא", "נאמר", "בו", "זהב", "ואין", "דנין", "דבר", "שאין", "בו", "זהב", "מדבר", "שיש", "בו", "זהב"]
def paragraph13 : List String := ["רב", "מרי", "אמר", "תעשנו", "כתיב", "תעשנו", "לזה", "ולא", "לאחר"]

def words : List String := paragraph12 ++ paragraph13
abbrev analogy215 (gold breastplate : Bool) := (!gold, breastplate)

def inPassage (p : Person) : Bool :=
  if p = «rav-mari» then decide ((words.drop 26).take 2 = ["רב", "מרי"]) else
  false

theorem textualCase  :
    (inPassage «rav-mari» = true ∧
     (words.drop 0).take 3 = ["אלא", "דנין", "מאבנט"] ∧
     (words.drop 16).take 10 = ["ואין", "דנין", "דבר", "שאין", "בו", "זהב", "מדבר", "שיש", "בו", "זהב"]) ∧
    ((analogy215 false false).1 = true ∧ (analogy215 true false).1 = false ∧ 24 / 3 = 8) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g b : Bool) :
    (inPassage «rav-mari» = true ∧
     (words.drop 26).take 9 = ["רב", "מרי", "אמר", "תעשנו", "כתיב", "תעשנו", "לזה", "ולא", "לאחר"]) ∧
    ((analogy215 g b).2 = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases b <;> decide

end Talmud.TheBeltAndTheBreastplate
