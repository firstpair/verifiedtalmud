import VerifiedTalmud.Catalog
/-! 33a:2. A true flag marks an apostate, who is presumed to have gone. The prohibition on the way there is not in question. -/
namespace Talmud.ApostatePilgrimReturn
open Catalog

def words : List String := ["והתניא", "ישראל", "ההולך", "לתרפות", "בין", "בהליכה", "בין", "בחזרה", "אסור", "אמר", "רב", "אשי", "כי", "תניא", "ההיא", "בישראל", "מומר", "דודאי", "אזיל"]

abbrev forbiddenOnReturn (apostate : Bool) := apostate

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 11).take 1 = ["אשי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 12).take 7 = ["כי", "תניא", "ההיא", "בישראל", "מומר", "דודאי", "אזיל"]) ∧
    (forbiddenOnReturn a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 4).take 5 = ["בין", "בהליכה", "בין", "בחזרה", "אסור"]) ∧
    (forbiddenOnReturn a ≠ forbiddenOnReturn b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ApostatePilgrimReturn
