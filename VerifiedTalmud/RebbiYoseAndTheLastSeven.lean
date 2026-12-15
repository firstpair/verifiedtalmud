import VerifiedTalmud.Catalog
/-! 2:13:3. The first flag marks Rebbi Yose’s view, the second the series of the last seven fasts. The gloss says he agrees about the last seven. Rebbi Yose of this Mishnah is the Tanna, taken to be rabbi-yose-b-chalafta. The flags are as before. His dispute in the Mishnah concerns the earlier series, not the last seven. -/
namespace Talmud.RebbiYoseAndTheLastSeven
open Catalog

def words : List String := ["(מוֹדֶה", "רִבִּי", "יוֹסֵה", "בְּשֶׁבַע", "הָאַחֲרוֹנוֹת.)"]

abbrev disputes (yoseView lastSeven : Bool) : Bool := yoseView && !lastSeven

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 1).take 3 = ["רִבִּי", "יוֹסֵה", "בְּשֶׁבַע"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 1).take 3 = ["רִבִּי", "יוֹסֵה", "בְּשֶׁבַע"]) ∧
    (disputes y true = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 3 = ["(מוֹדֶה", "רִבִּי", "יוֹסֵה"]) ∧
    (disputes true l = !l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.RebbiYoseAndTheLastSeven
