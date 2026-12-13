import VerifiedTalmud.Catalog
/-! 6:2:11. Only the specific twilight concern is represented. No general permission at other times follows. Treat the supplied distinction as the only varying condition in this comparison. -/
namespace Talmud.TwilightRemovalContrast
open Catalog

def words : List String := ["יוֹצְאִין", "בִּתְפִילִּין", "עֶרֶב", "שַׁבָּת", "עִם", "חֲשֵׁיכָה.", "וְאֵין", "יוֹצְאִין", "בְּסַנְדָּל", "מְסוּמָּר", "עֶרֶב", "שַׁבָּת", "עִם", "חֲשֵׁיכָה.", "מַה", "בֵין", "זֶה", "לָזֶה.", "זֶה", "דַּרְכּוֹ", "לַחֲלוֹץ.", "וְזֶה", "אֵין", "דַּרְכּוֹ", "לַחֲלוֹץ."]

abbrev precaution (twilight removes : Bool) := twilight = true ∧ removes = false

theorem textualCase (t : Bool) :
    ((words.drop 0).take 6 = ["יוֹצְאִין", "בִּתְפִילִּין", "עֶרֶב", "שַׁבָּת", "עִם", "חֲשֵׁיכָה."] ∧
     (words.drop 6).take 4 = ["וְאֵין", "יוֹצְאִין", "בְּסַנְדָּל", "מְסוּמָּר"] ∧
     (words.drop 18).take 3 = ["זֶה", "דַּרְכּוֹ", "לַחֲלוֹץ."]) ∧
    ((precaution t false ∧ ¬ precaution t true) ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 14).take 4 = ["מַה", "בֵין", "זֶה", "לָזֶה."] ∧
     (words.drop 21).take 4 = ["וְזֶה", "אֵין", "דַּרְכּוֹ", "לַחֲלוֹץ."]) ∧
    ((precaution true a ↔ precaution true b) ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TwilightRemovalContrast
