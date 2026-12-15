import VerifiedTalmud.Catalog
/-! 40b:7–8. By an a fortiori from those stoned, which works when stoning is the harsher death. The flags mark stoning as harsher and an inference drawn from stoning. For him burning is harsher, so the inference from stoning fails. Plain Rabbi Shimon in this tannaitic dispute is taken as Rabbi Shimon bar Yoḥai. -/
namespace Talmud.BurningLearnedFromStoningOnlyForTheRabbis
open Catalog

def paragraph7 : List String := ["ואתו", "נחנקין", "בק\"ו", "מנסקלין", "ומנהרגין", "ואתו", "נשרפין", "בקל", "וחומר", "מנסקלים"]
def paragraph8 : List String := ["הניחא", "לרבנן", "דאמרי", "סקילה", "חמורה", "אלא", "לרבי", "שמעון", "דאמר", "שריפה", "חמורה", "מאי", "איכא", "למימר"]

def words : List String := paragraph7 ++ paragraph8
abbrev inferenceHolds (stoningHarsher fromStoning : Bool) : Bool := !fromStoning || stoningHarsher

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 16).take 2 = ["לרבי", "שמעון"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 5).take 5 = ["ואתו", "נשרפין", "בקל", "וחומר", "מנסקלים"]) ∧
    (inferenceHolds true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 16).take 5 = ["לרבי", "שמעון", "דאמר", "שריפה", "חמורה"]) ∧
    (inferenceHolds false true = false ∧ inferenceHolds s false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BurningLearnedFromStoningOnlyForTheRabbis
