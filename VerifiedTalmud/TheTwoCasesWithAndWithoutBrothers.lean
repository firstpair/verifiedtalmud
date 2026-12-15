import VerifiedTalmud.Catalog
/-! 43a:1–2. Follow the aligned contrast between certain ineffectiveness and possible validity. The first coordinate tracks disqualification where other brothers exist. The second coordinate tracks requiring halitza from this individual alone. Switching the presence of brothers moves the practical difference from one coordinate to the other. -/
namespace Talmud.TheTwoCasesWithAndWithoutBrothers
open Catalog

def paragraph1 : List String := ["לפסול", "במקום", "אחים"]
def paragraph2 : List String := ["ולחלוץ", "שלא", "במקום", "אחים", "איכא", "בינייהו:"]

def words : List String := paragraph1 ++ paragraph2
abbrev consequences (possiblyEffective brothers : Bool) := (possiblyEffective && brothers, possiblyEffective && !brothers)

theorem textualCase (p : Bool) :
    ((words.drop 0).take 3 = ["לפסול", "במקום", "אחים"]) ∧
    ((consequences p true).1 = p ∧ (consequences p false).1 = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (b : Bool) :
    ((words.drop 3).take 6 = ["ולחלוץ", "שלא", "במקום", "אחים", "איכא", "בינייהו:"]) ∧
    (consequences true b ≠ consequences false b ∧ (consequences true b).2 = !b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TheTwoCasesWithAndWithoutBrothers
