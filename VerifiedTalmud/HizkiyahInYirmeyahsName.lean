import VerifiedTalmud.Catalog
/-! 10:2:4. Record the attribution stated in this line. The chain has one link. The ruling extends the case even to documents deposited in Rome. -/
namespace Talmud.HizkiyahInYirmeyahsName
open Catalog

def words : List String := ["רִבִּי", "חִזְקִיָּה", "בְּשֵׁם", "רִבִּי", "יִרְמְיָה", "וַאֲפִילוּ", "נְתוּנִּין", "בְּרוֹמֵי."]

abbrev source (p : Person) : Option Person := if p = «rabbi-hizkiyah» then some «rabbi-yirmeyah» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hizkiyah» then decide ((words.drop 1).take 1 = ["חִזְקִיָּה"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 4).take 1 = ["יִרְמְיָה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-hizkiyah» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 0).take 5 = ["רִבִּי", "חִזְקִיָּה", "בְּשֵׁם", "רִבִּי", "יִרְמְיָה"]) ∧
    (source «rabbi-hizkiyah» = some «rabbi-yirmeyah») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-hizkiyah» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 5).take 3 = ["וַאֲפִילוּ", "נְתוּנִּין", "בְּרוֹמֵי."]) ∧
    (source «rabbi-yirmeyah» = none ∧ source «rabbi-hizkiyah» ≠ source «rabbi-yirmeyah») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HizkiyahInYirmeyahsName
