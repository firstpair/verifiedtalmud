import VerifiedTalmud.Catalog
/-! 52b:3. The teaching counts five handfuls. Rava argues that the premise would sometimes yield seven. The contradiction is Rava’s ground for rejecting the premise. -/
namespace Talmud.FiveOrSevenHandfuls
open Catalog

def words : List String := ["אמר", "רבא", "ת\"ש", "ה'", "קמצין", "הן", "ואם", "איתא", "זימנין", "דמשכחת", "לה", "ז'"]

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (h : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 4).take 2 = ["קמצין", "הן"]) ∧
    (h = 5 → h + 2 = 7) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (h : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 8).take 3 = ["זימנין", "דמשכחת", "לה"]) ∧
    (h = 5 → h ≠ 7) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FiveOrSevenHandfuls
