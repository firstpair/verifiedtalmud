import VerifiedTalmud.Catalog
/-! 2b:11. The flags mark sowing mixed kinds, maintaining them, and Rabbi Akiva’s view. Rabbi Akiva holds that one who maintains them is flogged as well. By inference the first tanna does not flog for maintaining alone. -/
namespace Talmud.EvenOneWhoMaintainsKilayim
open Catalog

def words : List String := ["והא", "מדקתני", "סיפא", "ר\"ע", "אומר", "אף", "המקיים", "מכלל", "דתנא", "קמא", "לאו", "משום", "מקיים", "הוא"]

abbrev flogged (sows maintains akivaView : Bool) : Bool := sows || (akivaView && maintains)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 3).take 1 = ["ר\"ע"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 3).take 4 = ["ר\"ע", "אומר", "אף", "המקיים"]) ∧
    (flogged s true true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 7).take 7 = ["מכלל", "דתנא", "קמא", "לאו", "משום", "מקיים", "הוא"]) ∧
    (flogged false m false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.EvenOneWhoMaintainsKilayim
