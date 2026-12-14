import VerifiedTalmud.Catalog
/-! 74a:3–4. Each has knots that release water when cut, which would cook the meat. The flags mark knots and knots that are smooth and need no cutting. Its knots are smooth and do not release water; only rough knots disqualify a spit. -/
namespace Talmud.SpitsThatDrawOutWater
open Catalog

def paragraph3 : List String := ["וניתי", "של", "אלון", "של", "חרוב", "ושל", "שקמה", "איידי", "דאית", "ביה", "קיטרי", "מפיק", "מיא"]
def paragraph4 : List String := ["של", "רמון", "נמי", "אית", "ביה", "קיטרי", "שיעי", "קיטרי", "ואבע\"א", "בנבגא", "בר", "שתא", "דלית", "ביה", "קיטרי", "והא", "איכא", "בי", "פסקיה", "דמפיק", "לבי", "פסקיה", "לבר"]

def words : List String := paragraph3 ++ paragraph4
abbrev fitSpit (hasKnots smoothKnots : Bool) : Bool := !hasKnots || smoothKnots

theorem textualCase (s : Bool) :
    ((words.drop 7).take 6 = ["איידי", "דאית", "ביה", "קיטרי", "מפיק", "מיא"]) ∧
    (fitSpit true false = false ∧ fitSpit false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (k s : Bool) :
    ((words.drop 13).take 8 = ["של", "רמון", "נמי", "אית", "ביה", "קיטרי", "שיעי", "קיטרי"]) ∧
    (fitSpit true true = true ∧ (fitSpit k s = false ↔ k = true ∧ s = false)) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases s <;> decide

end Talmud.SpitsThatDrawOutWater
