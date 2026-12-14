import VerifiedTalmud.Catalog
/-! 54b:8. A true flag means the hunter breaks the wings of each bird as it is caught. The parable gives the habit as the only factor. -/
namespace Talmud.HunterClipsWings
open Catalog

def words : List String := ["כי", "אתא", "רב", "דימי", "אמר", "משל", "לצייד", "שצד", "צפרים", "אם", "ראשון", "ראשון", "משבר", "כנפיו", "משתמר", "ואם", "לאו", "אין", "משתמר"]

abbrev secured (clipsEach : Bool) := clipsEach

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 3).take 1 = ["דימי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-dimi» = true ∧
     (words.drop 9).take 6 = ["אם", "ראשון", "ראשון", "משבר", "כנפיו", "משתמר"]) ∧
    (secured c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-dimi» = true ∧
     (words.drop 15).take 4 = ["ואם", "לאו", "אין", "משתמר"]) ∧
    (secured a ≠ secured b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.HunterClipsWings
