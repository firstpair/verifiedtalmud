import VerifiedTalmud.Catalog
/-! 25a:13–14. Even for Shabbat it does not help; the first flag marks a partition on the mound itself, which is not the case. A partition on the mound itself is effective, since one dwells within the upper partitions. -/
namespace Talmud.PartitionBesideOrOnTheMound
open Catalog

def paragraph13 : List String := ["ורב", "ששת", "אמר", "אף", "בשבת", "נמי", "לא", "הועיל", "תסתיים"]
def paragraph14 : List String := ["אמר", "רב", "חסדא", "ומודה", "לי", "רב", "ששת", "שאם", "עשה", "מחיצה", "על", "התל", "שהועיל"]

def words : List String := paragraph13 ++ paragraph14
abbrev partitionWorks (onMound sheshetView : Bool) := onMound

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 0).take 4 = ["ורב", "ששת", "אמר", "אף"]) else
  if p = «rav-chisda» then decide ((words.drop 9).take 4 = ["אמר", "רב", "חסדא", "ומודה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 3).take 5 = ["אף", "בשבת", "נמי", "לא", "הועיל"]) ∧
    (partitionWorks false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 16).take 6 = ["שאם", "עשה", "מחיצה", "על", "התל", "שהועיל"]) ∧
    (partitionWorks true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.PartitionBesideOrOnTheMound
