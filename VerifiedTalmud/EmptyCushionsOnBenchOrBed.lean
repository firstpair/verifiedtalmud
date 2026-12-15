import VerifiedTalmud.Catalog
/-! 9:1:10. Compare a stone bench with a bed. The qualification concerning filling operates on the bench. The bed exclusion covers both states of the cushion. -/
namespace Talmud.EmptyCushionsOnBenchOrBed
open Catalog

def words : List String := ["בַּכָּרִים", "וּבַכְּסָתוֹת", "מוּתָּר.", "הָדָא", "דְתֵימַר", "בְּרֵיקָן", "אֲבָל", "בְּמָלֵא", "אָסוּר", "בְּנָתוּן", "עַל", "גַּבֵּי", "מַסְטְוָוה", "אֲבָל", "בְּנָתוּן", "עַל", "גַּבֵּי", "הַמִּיטָּה", "אֲפִילוּ", "רֵיקָן", "אָסוּר."]

abbrev allowed71 (filled bed : Bool) := !filled && !bed

theorem textualCase (b : Bool) :
    ((words.drop 0).take 9 = ["בַּכָּרִים", "וּבַכְּסָתוֹת", "מוּתָּר.", "הָדָא", "דְתֵימַר", "בְּרֵיקָן", "אֲבָל", "בְּמָלֵא", "אָסוּר"] ∧
     (words.drop 9).take 4 = ["בְּנָתוּן", "עַל", "גַּבֵּי", "מַסְטְוָוה"]) ∧
    ((allowed71 false b ≠ allowed71 true b) ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (f : Bool) :
    ((words.drop 13).take 8 = ["אֲבָל", "בְּנָתוּן", "עַל", "גַּבֵּי", "הַמִּיטָּה", "אֲפִילוּ", "רֵיקָן", "אָסוּר."]) ∧
    (allowed71 f true = false ∧ (allowed71 f false = true ↔ f = false)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.EmptyCushionsOnBenchOrBed
