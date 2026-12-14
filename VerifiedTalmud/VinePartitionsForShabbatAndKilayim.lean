import VerifiedTalmud.Catalog
/-! 11b:1. The flags mark use for Shabbat and Rabbi Yoḥanan’s view. On the first view the braid counts for diverse kinds but never for Shabbat. Rabbi Yoḥanan holds that as it is no partition for Shabbat, so it is none for diverse kinds. -/
namespace Talmud.VinePartitionsForShabbatAndKilayim
open Catalog

def words : List String := ["פיאה", "מותרת", "לענין", "כלאים", "אבל", "לא", "לשבת", "ור'", "יוחנן", "אמר", "כמחיצות", "לשבת", "דלא", "כך", "מחיצות", "לכלאים", "דלא"]

abbrev partitionCounts (forShabbat yochanansView : Bool) : Bool := !yochanansView && !forShabbat

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 3 = ["ור'", "יוחנן", "אמר"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 7 = ["פיאה", "מותרת", "לענין", "כלאים", "אבל", "לא", "לשבת"]) ∧
    (partitionCounts false false = true ∧ partitionCounts true y = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 7 = ["כמחיצות", "לשבת", "דלא", "כך", "מחיצות", "לכלאים", "דלא"]) ∧
    (partitionCounts s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.VinePartitionsForShabbatAndKilayim
