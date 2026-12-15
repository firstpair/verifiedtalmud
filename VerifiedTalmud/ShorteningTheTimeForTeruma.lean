import VerifiedTalmud.Catalog
/-! 75b:16. In the teaching before Rav, use the last permissible time as the limit. Ignore constraints other than the Sabbatical proceeds. Ordinary teruma has no such cutoff. Test the first modeled instant beyond it. -/
namespace Talmud.ShorteningTheTimeForTeruma
open Catalog

def words : List String := ["גמ׳", "תני", "תנא", "קמיה", "דרב", "שביעית", "אין", "לוקחין", "בדמיה", "תרומה", "מפני", "שממעטין", "באכילתה"]

abbrev edible (withProceeds : Bool) (limit time : Nat) := withProceeds = true → time ≤ limit

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 4).take 1 = ["דרב"]) else
  false

theorem textualCase (l t : Nat) :
    (inPassage «rav» = true ∧
     (words.drop 1).take 9 = ["תני", "תנא", "קמיה", "דרב", "שביעית", "אין", "לוקחין", "בדמיה", "תרומה"]) ∧
    (edible true l t → edible false l t) := by
  refine ⟨by decide, ?_⟩
  simp [edible]

theorem consequence (l : Nat) :
    (inPassage «rav» = true ∧
     (words.drop 10).take 3 = ["מפני", "שממעטין", "באכילתה"]) ∧
    (edible false l (l+1) ∧ ¬ edible true l (l+1)) := by
  refine ⟨by decide, ?_⟩
  simp [edible]

end Talmud.ShorteningTheTimeForTeruma
