import VerifiedTalmud.Catalog
/-! 59b:17–18. The second flag marks a woman standing, whose discharge is presumed hers; that case holds under any view. The first flag marks Rabbi Shimon’s view; under it the blood is presumed hers whether they stand or sit. Rabbi Shimon of the mishna is taken as shimon-bar-yochai. -/
namespace Talmud.StandingOrSittingRabbiShimon
open Catalog

def paragraph17 : List String := ["איבעיא", "להו", "איש", "ואשה", "יושבין", "מה", "לי", "א\"ר", "שמעון", "כי", "אמר", "רבי", "שמעון", "עומדת", "דדחיק", "לה", "עלמא", "ויושבת", "דחד", "ספק", "אבל", "בספק", "ספקא", "לא", "אמר", "או", "דלמא", "לא", "שנה"]
def paragraph18 : List String := ["ת\"ש", "כיון", "דא\"ר", "שמעון", "חזקת", "דמים", "מן", "האשה", "ל\"ש", "עומדין", "ולא", "שנא", "יושבין"]

def words : List String := paragraph17 ++ paragraph18
abbrev presumedWomans (followsRShimon standing : Bool) : Bool := followsRShimon || standing

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 8).take 1 = ["שמעון"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 9).take 8 = ["כי", "אמר", "רבי", "שמעון", "עומדת", "דדחיק", "לה", "עלמא"]) ∧
    (presumedWomans r true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 33).take 4 = ["חזקת", "דמים", "מן", "האשה"]) ∧
    (presumedWomans true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.StandingOrSittingRabbiShimon
