import VerifiedTalmud.Catalog
/-! 101b:8–9. The flags mark that the meat was left overnight (notar) and that the blood had already been sprinkled. Rabbi Shimon (in a baraita, taken as Rabbi Shimon bar Yoḥai) says some leftover contracts food impurity and some does not. Left overnight before the sprinkling, it was never fit to eat and does not contract food impurity; left overnight after the sprinkling, it does. -/
namespace Talmud.LeftoverBeforeAndAfterSprinkling
open Catalog

def paragraph8 : List String := ["מיתיבי", "ר'", "שמעון", "אומר", "יש", "נותר", "שהוא", "מטמא", "טומאת", "אוכלין", "ויש", "נותר", "שאינו", "מטמא", "טומאת", "אוכלין"]
def paragraph9 : List String := ["כיצד", "לן", "לפני", "זריקה", "אינו", "מטמא", "טומאת", "אוכלין", "לאחר", "זריקה", "מטמא", "טומאת", "אוכלין"]

def words : List String := paragraph8 ++ paragraph9
abbrev foodImpurity (leftOver afterSprinkling : Bool) : Bool := !leftOver || afterSprinkling

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 2).take 1 = ["שמעון"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 4).take 9 = ["יש", "נותר", "שהוא", "מטמא", "טומאת", "אוכלין", "ויש", "נותר", "שאינו"]) ∧
    (foodImpurity true true = true ∧ foodImpurity x false = !x) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 24).take 5 = ["לאחר", "זריקה", "מטמא", "טומאת", "אוכלין"]) ∧
    (foodImpurity true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.LeftoverBeforeAndAfterSprinkling
