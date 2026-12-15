import VerifiedTalmud.Catalog
/-! 80b:1–2. In the first answer the case is different because the alley has no partitions, so its residents may be compelled to make some partition. The first flag marks existing partitions, the second whether the eiruv is a side matter; with partitions standing, nobody is compelled. The other version says the eiruv is a side matter, not an adjustment of the alley itself, so one cannot be compelled to take part even where there are no partitions. -/
namespace Talmud.PartitionsAndTheSideMatter
open Catalog

def paragraph1 : List String := ["שאני", "התם", "דליכא", "מחיצות"]
def paragraph2 : List String := ["ל\"א", "מצד", "שאני"]

def words : List String := paragraph1 ++ paragraph2
abbrev compelled (partitions sideMatter : Bool) : Bool := !partitions && !sideMatter

theorem textualCase (s : Bool) :
    ((words.drop 0).take 4 = ["שאני", "התם", "דליכא", "מחיצות"]) ∧
    (compelled true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    ((words.drop 4).take 3 = ["ל\"א", "מצד", "שאני"]) ∧
    (compelled false true = false ∧ compelled false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PartitionsAndTheSideMatter
