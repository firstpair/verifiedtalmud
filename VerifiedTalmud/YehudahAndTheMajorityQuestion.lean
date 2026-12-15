import VerifiedTalmud.Catalog
/-! 78b:9–10. For the majority clause compare ordinary water to purification water in the same units. This expresses the threshold under discussion. Using whole units, equality fails and the next unit suffices. The Gemara asks how this rule fits Yehuda’s visual comparison elsewhere. -/
namespace Talmud.YehudahAndTheMajorityQuestion
open Catalog

def paragraph9 : List String := ["מלא", "מי", "חטאת", "עד", "שירבו", "המים", "על", "מי", "חטאת"]
def paragraph10 : List String := ["מאן", "שמעת", "ליה", "דאית", "ליה", "רואין", "רבי", "יהודה", "וקתני", "דסגי", "ליה", "ברובא"]

def words : List String := paragraph9 ++ paragraph10
abbrev majority (ordinary sacred : Nat) := sacred < ordinary

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 15).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 17).take 4 = ["וקתני", "דסגי", "ליה", "ברובא"]) ∧
    (majority a b ↔ a + b < 2*a) := by
  refine ⟨by decide, ?_⟩
  unfold majority; omega

theorem consequence (a b : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 6 = ["עד", "שירבו", "המים", "על", "מי", "חטאת"] ∧
     (words.drop 9).take 8 = ["מאן", "שמעת", "ליה", "דאית", "ליה", "רואין", "רבי", "יהודה"]) ∧
    (majority (b+1) b ∧ ¬ majority b b ∧ (majority a b → b+1 ≤ a)) := by
  refine ⟨by decide, ?_⟩
  unfold majority; omega

end Talmud.YehudahAndTheMajorityQuestion
