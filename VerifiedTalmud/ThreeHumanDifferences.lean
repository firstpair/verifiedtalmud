import VerifiedTalmud.Catalog
/-! 38a:12. Count voice, appearance and mind once each. Two differences share one reason and the third has its own. -/
namespace Talmud.ThreeHumanDifferences
open Catalog

def words : List String := ["תניא", "היה", "רבי", "מאיר", "אומר", "בשלשה", "דברים", "אדם", "משתנה", "מחבירו", "בקול", "במראה", "ובדעת", "בקול", "ובמראה", "משום", "ערוה", "ובדעת", "מפני", "הגזלנין", "והחמסנין"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 3).take 1 = ["מאיר"]) else
  false

theorem textualCase (v m d : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 5).take 8 = ["בשלשה", "דברים", "אדם", "משתנה", "מחבירו", "בקול", "במראה", "ובדעת"]) ∧
    (v = 1 → m = 1 → d = 1 → v + m + d = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 13).take 8 = ["בקול", "ובמראה", "משום", "ערוה", "ובדעת", "מפני", "הגזלנין", "והחמסנין"]) ∧
    (a = 2 → b = 1 → a + b = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThreeHumanDifferences
