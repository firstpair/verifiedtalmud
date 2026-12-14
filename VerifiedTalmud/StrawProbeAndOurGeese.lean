import VerifiedTalmud.Catalog
/-! 56b:1–2. The first flag marks that a wheat straw dragged over the membrane catches, the second that the probe was made; a perforation is found only when a probe catches. Rav Sheizvi counts our geese as water birds (first flag), for which a crushed skull alone renders the bird a tereifa, whether or not the membrane is pierced (second flag). -/
namespace Talmud.StrawProbeAndOurGeese
open Catalog

def paragraph1 : List String := ["בגילא", "דחיטתא"]
def paragraph2 : List String := ["אמר", "רב", "שיזבי", "הני", "אווזי", "דידן", "כעוף", "של", "מים", "דמיין:"]

def words : List String := paragraph1 ++ paragraph2
abbrev foundPierced (strawCatches probed : Bool) := strawCatches && probed
abbrev tereifaOnCrushedSkull (waterBird membranePierced : Bool) := waterBird || membranePierced

def inPassage (p : Person) : Bool :=
  if p = «rav-sheizvi» then decide ((words.drop 2).take 3 = ["אמר", "רב", "שיזבי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-sheizvi» = true ∧
     (words.drop 0).take 2 = ["בגילא", "דחיטתא"]) ∧
    (foundPierced c true = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-sheizvi» = true ∧
     (words.drop 5).take 6 = ["הני", "אווזי", "דידן", "כעוף", "של", "מים"]) ∧
    (tereifaOnCrushedSkull true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.StrawProbeAndOurGeese
