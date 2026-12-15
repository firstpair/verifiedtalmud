import VerifiedTalmud.Catalog
/-! 5:1:6. From hours described by five words: brazen, harsh, evil, going out, and rushing to come into the world. Rebbi Hezekiah in the name of Rebbi Abbahu. -/
namespace Talmud.RescueFromHarshHours
open Catalog

def words : List String := ["רִבִּי", "חִזְקִיָּה", "בְּשֵׁם", "רִבִּי", "אַבָּהוּ", "יְהִי", "רָצוֹן", "מִלְּפָנֶיךָ", "יי", "אֱלֹהֵינוּ", "וֵאלֹהֵי", "אֲבוֹתֵינוּ", "שֶׁתַּצִּילֵנוּ", "מִשָּׁעוֹת", "הַחֲצוּפוֹת", "הַקָּשׁוֹת", "הָרָעוֹת", "הַיּוֹצְאוֹת", "הַמִּתְרַגְּשׁוֹת", "לָבוֹא", "לָעוֹלָם."]

abbrev hourKinds : List String := ["brazen", "harsh", "evil", "going out", "rushing"]
abbrev chain : List Person := [«rabbi-hizkiyah», «rabbi-abahu»]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hizkiyah» then decide ((words.drop 0).take 2 = ["רִבִּי", "חִזְקִיָּה"]) else
  if p = «rabbi-abahu» then decide ((words.drop 3).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-hizkiyah» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 12).take 7 = ["שֶׁתַּצִּילֵנוּ", "מִשָּׁעוֹת", "הַחֲצוּפוֹת", "הַקָּשׁוֹת", "הָרָעוֹת", "הַיּוֹצְאוֹת", "הַמִּתְרַגְּשׁוֹת"]) ∧
    (hourKinds.length = 5 ∧ "harsh" ∈ hourKinds) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-hizkiyah» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 0).take 5 = ["רִבִּי", "חִזְקִיָּה", "בְּשֵׁם", "רִבִּי", "אַבָּהוּ"]) ∧
    (chain.length = 2 ∧ chain.getLast? = some «rabbi-abahu») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RescueFromHarshHours
