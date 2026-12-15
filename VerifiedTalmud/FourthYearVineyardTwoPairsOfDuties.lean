import VerifiedTalmud.Catalog
/-! 54b:5–6. In the mishna cited to elucidate Meir, true selects Beit Hillel and false Beit Shammai. Taking everything to the press excludes the two gifts for the poor. Each duty falls to exactly one school. -/
namespace Talmud.FourthYearVineyardTwoPairsOfDuties
open Catalog

def paragraph5 : List String := ["כר\"מ", "במעשר", "מאי", "היא", "דתנן", "כרם", "רבעי", "ב\"ש", "אומרים", "אין", "לו", "חומש", "ואין", "לו", "ביעור", "וב\"ה", "אומרים", "יש", "לו"]
def paragraph6 : List String := ["ב\"ש", "אומרים", "יש", "לו", "פרט", "ויש", "לו", "עוללות", "וב\"ה", "אומרים", "כולו", "לגת"]

def words : List String := paragraph5 ++ paragraph6
abbrev comparison := «rabbi-meir»
inductive Duty where | fifth | removal | fallen | clusters deriving DecidableEq
abbrev duties (hillel : Bool) := if hillel then [Duty.fifth,.removal] else [Duty.fallen,.clusters]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 0).take 1 = ["כר\"מ"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 4 = ["כר\"מ", "במעשר", "מאי", "היא"] ∧
     (words.drop 9).take 10 = ["אין", "לו", "חומש", "ואין", "לו", "ביעור", "וב\"ה", "אומרים", "יש", "לו"]) ∧
    (comparison = «rabbi-meir» ∧ (.fifth ∈ duties h ↔ .removal ∈ duties h)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (d : Duty) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 21).take 10 = ["יש", "לו", "פרט", "ויש", "לו", "עוללות", "וב\"ה", "אומרים", "כולו", "לגת"]) ∧
    (d ∈ duties true ↔ d ∉ duties false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.FourthYearVineyardTwoPairsOfDuties
