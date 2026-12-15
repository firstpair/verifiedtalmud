import VerifiedTalmud.Catalog
/-! 89b:13. The first flag marks the thin partition, the second that it faces the garden of his house. Rava says sometimes it does. When the partition was built facing his garden rather than the roofs, it forbids. -/
namespace Talmud.ThinPartitionThatForbids
open Catalog

def words : List String := ["אמר", "רבא", "פעמים", "שהדקה", "לאיסור", "היכי", "דמי", "דעבידא", "להדי", "תרביצא", "דביתיה", "דאמר"]

abbrev prohibits (thinPartition facesGarden : Bool) : Bool := thinPartition && facesGarden

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 5 = ["אמר", "רבא", "פעמים", "שהדקה", "לאיסור"]) ∧
    (prohibits true g = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (t : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 7).take 4 = ["דעבידא", "להדי", "תרביצא", "דביתיה"]) ∧
    (prohibits t true = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ThinPartitionThatForbids
