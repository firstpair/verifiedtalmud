import VerifiedTalmud.Catalog
/-! 43a:1. Model the rhetorical question by excluding receipt without the prior teaching of Rabbi Yehuda HaNasi. A necessary source need not guarantee subsequent transmission or independent endorsement. -/
namespace Talmud.HiyyasDependenceOnTheEarlierTeaching
open Catalog

def words : List String := ["וכי", "רבי", "לא", "שנאה", "ר'", "חייא", "מנין", "לו"]

abbrev chain := [«rabi»,«rabbi-chiyya»]
abbrev consistent (taught received : Bool) := taught || !received

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 1).take 1 = ["רבי"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 4).take 2 = ["ר'", "חייא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 0).take 8 = ["וכי", "רבי", "לא", "שנאה", "ר'", "חייא", "מנין", "לו"]) ∧
    (chain.Nodup ∧ (consistent t true = true ↔ t = true)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 1).take 7 = ["רבי", "לא", "שנאה", "ר'", "חייא", "מנין", "לו"]) ∧
    (consistent true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.HiyyasDependenceOnTheEarlierTeaching
