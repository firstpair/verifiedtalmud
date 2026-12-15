import VerifiedTalmud.Catalog
/-! 30a:3–6. The wall requirement and the lack of redemption supply different reasons for taking one rule more seriously. The first two coordinates track those separate grounds. Read either scriptural suspicion as sufficient. The third input is a separate reason to suspect a purity violation. -/
namespace Talmud.IndependentGroundsForSuspicion
open Catalog

def paragraph3 : List String := ["מתני׳", "החשוד", "על", "השביעית", "אינו", "חשוד", "על", "המעשרות", "החשוד", "על", "המעשרות", "אינו", "חשוד", "על", "השביעית", "החשוד", "על", "זה", "ועל", "זה", "חשוד", "על", "הטהרות", "ויש", "שהוא", "חשוד", "על", "הטהרות", "ואינו", "חשוד", "לא", "על", "זה", "ולא", "על", "זה", "זה", "הכלל", "החשוד", "על", "דבר", "לא", "דנו", "ולא", "מעידו:"]
def paragraph4 : List String := ["גמ׳", "מאי", "טעמא", "שביעית", "לא", "בעיא", "חומה", "מעשר", "כיון", "דבעי", "חומה", "חמיר", "ליה:"]
def paragraph5 : List String := ["החשוד", "על", "המעשר:", "מאי", "טעמא", "מעשר", "אית", "ליה", "פדיון", "שביעית", "כיון", "דקא", "מיתסרא", "ליה", "ולית", "ליה", "פדיון", "חמירא", "ליה:"]
def paragraph6 : List String := ["החשוד", "על", "זה", "ועל", "זה:", "כיון", "דחשיד", "אדאורייתא", "כ\"ש", "אדרבנן:"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
abbrev suspicions (seventh tithe purity : Bool) := (seventh, tithe, seventh || tithe || purity)

theorem textualCase  :
    ((words.drop 1).take 7 = ["החשוד", "על", "השביעית", "אינו", "חשוד", "על", "המעשרות"] ∧
     (words.drop 8).take 7 = ["החשוד", "על", "המעשרות", "אינו", "חשוד", "על", "השביעית"]) ∧
    ((suspicions true false false).2.1 = false ∧ (suspicions false true false).1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s t p : Bool) :
    ((words.drop 23).take 13 = ["ויש", "שהוא", "חשוד", "על", "הטהרות", "ואינו", "חשוד", "לא", "על", "זה", "ולא", "על", "זה"] ∧
     (words.drop 82).take 5 = ["כיון", "דחשיד", "אדאורייתא", "כ\"ש", "אדרבנן:"]) ∧
    (((suspicions s t p).2.2 = true ∧ s = false ∧ t = false) ↔ s = false ∧ t = false ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> cases p <;> decide

end Talmud.IndependentGroundsForSuspicion
