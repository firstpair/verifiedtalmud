import VerifiedTalmud.Catalog
/-! 2:8:4. A true flag means he sold them and betrothed with the money. A true flag marks robbed property. The speaker is written Rabbi Ḥanina without further identification. -/
namespace Talmud.BetrothalWithProceeds
open Catalog

def words : List String := ["מְכָרָן", "וְקִידֵּשׁ", "בִּדְמֵיהֶן", "מְקוּדָּשׁ.", "רִבִּי", "חַגַּיי", "בְשֵׁם", "רִבִּי", "זְעִירָא.", "בְּשֶׁאֵין", "דְּמֵיהֶן.", "אָמַר", "רִבִּי", "חֲנִינָה.", "זֹאת", "אוֹמֶרֶת", "שֶׁאֵין", "מְקַדְּשִׁין", "בִּגְזֵילָה."]

abbrev betrothed (soldFirst : Bool) := soldFirst
abbrev valid (robbed : Bool) := !robbed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-haggai» then decide ((words.drop 5).take 1 = ["חַגַּיי"]) else
  if p = «rav-zera» then decide ((words.drop 8).take 1 = ["זְעִירָא."]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-haggai» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 0).take 4 = ["מְכָרָן", "וְקִידֵּשׁ", "בִּדְמֵיהֶן", "מְקוּדָּשׁ."]) ∧
    (betrothed s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-haggai» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 16).take 3 = ["שֶׁאֵין", "מְקַדְּשִׁין", "בִּגְזֵילָה."]) ∧
    (valid r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.BetrothalWithProceeds
