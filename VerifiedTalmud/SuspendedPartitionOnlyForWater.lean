import VerifiedTalmud.Catalog
/-! 48a:8–9. The first flag is a partition that hangs without reaching the ground; the second is a partition over water. A ruin is not water. The Sages were lenient only with water. -/
namespace Talmud.SuspendedPartitionOnlyForWater
open Catalog

def paragraph8 : List String := ["כדרבי", "טבלא", "דבעא", "מיניה", "רבי", "טבלא", "מרב", "מחיצה", "תלויה", "מהו", "שתתיר", "בחורבה"]
def paragraph9 : List String := ["א\"ל", "אין", "מחיצה", "תלויה", "מתרת", "אלא", "במים", "קל", "הוא", "שהקילו", "חכמים", "במים:"]

def words : List String := paragraph8 ++ paragraph9
abbrev partitionPermits (suspended overWater : Bool) := !suspended || overWater

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tavla» then decide ((words.drop 4).take 2 = ["רבי", "טבלא"]) else
  if p = «rav» then decide ((words.drop 6).take 1 = ["מרב"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-tavla» = true ∧
     inPassage «rav» = true ∧
     (words.drop 7).take 5 = ["מחיצה", "תלויה", "מהו", "שתתיר", "בחורבה"]) ∧
    (partitionPermits true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-tavla» = true ∧
     inPassage «rav» = true ∧
     (words.drop 13).take 6 = ["אין", "מחיצה", "תלויה", "מתרת", "אלא", "במים"]) ∧
    (partitionPermits true w = w ∧ partitionPermits false w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.SuspendedPartitionOnlyForWater
