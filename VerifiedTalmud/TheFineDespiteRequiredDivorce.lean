import VerifiedTalmud.Catalog
/-! 60a:1. Rav Huna reports Rav and Rav Aha bar Yaakov explains the consequence at 59b:11–60a:1. In the seduction case assume the fine otherwise due. Record fine and divorce in that order. Compare the two cases after marriage in Rav Aha bar Yaakov’s explanation of Rav’s rule transmitted by Rav Huna. Only the divorce flag varies. -/
namespace Talmud.TheFineDespiteRequiredDivorce
open Catalog

def words : List String := ["שאין", "משלם", "קנס", "במפותה"]

def context59bp11 : List String := ["אם", "נשא", "נשוי:", "אמר", "רב", "הונא", "אמר", "רב", "ומוציא", "בגט", "ואלא", "הא", "דקתני", "אם", "נשא", "נשוי", "אמר", "רב", "אחא", "בר", "יעקב", "לומר"]
abbrev liabilities1755 (married prohibited : Bool) := (!married, married && prohibited)
def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((context59bp11.drop 4).take 2 = ["רב", "הונא"]) else
  if p = «rav» then decide ((context59bp11.drop 7).take 1 = ["רב"]) else
  if p = «rav-aha-b-yaakov» then decide ((context59bp11.drop 17).take 4 = ["רב", "אחא", "בר", "יעקב"]) else
  false

theorem textualCase (m p : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 0).take 4 = ["שאין", "משלם", "קנס", "במפותה"]) ∧
    (liabilities1755 m p = (false,true) ↔ m = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 0).take 4 = ["שאין", "משלם", "קנס", "במפותה"]) ∧
    ((liabilities1755 true p).1 = false ∧ (liabilities1755 true p).2 = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheFineDespiteRequiredDivorce
