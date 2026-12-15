import VerifiedTalmud.Catalog
/-! 44a:1–2. Amounts are counted in eighths of an olive-bulk; the flag says we follow Abaye. Abaye held that burning less than an olive-bulk counts; the rule excludes that, since burning counts only from an olive-bulk. Amounts are in eighths of an olive-bulk: the forbidden part and the permitted part eaten with it. The Gemara agrees that for leaven on Passover too the permitted joins the forbidden to make up the olive-bulk. -/
namespace Talmud.LessThanAnOliveBulkOnTheAltar
open Catalog

def paragraph1 : List String := ["לענין", "חמץ", "בפסח", "נמי"]
def paragraph2 : List String := ["אין", "הכי", "נמי", "ולאפוקי", "מדאביי", "דאמר", "יש", "הקטרה", "לפחות", "מכזית", "קמשמע", "לן", "דהקטרה", "לאו", "לפחות", "מכזית"]

def words : List String := paragraph1 ++ paragraph2
abbrev burningCounts (eighths : Nat) (abayeView : Bool) : Bool := abayeView || decide (eighths ≥ 8)
abbrev liableEating (forbidden permitted : Nat) : Bool := decide (forbidden ≥ 1) && decide (forbidden + permitted ≥ 8)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 7).take 2 = ["ולאפוקי", "מדאביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 16).take 4 = ["דהקטרה", "לאו", "לפחות", "מכזית"]) ∧
    (burningCounts 4 true = true ∧ burningCounts 4 false = false ∧ burningCounts 8 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f p : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 4 = ["לענין", "חמץ", "בפסח", "נמי"]) ∧
    (f ≥ 1 → f + p ≥ 8 → liableEating f p = true) := by
  refine ⟨by decide, ?_⟩
  intro h1 h2
  simp [liableEating]
  omega

end Talmud.LessThanAnOliveBulkOnTheAltar
