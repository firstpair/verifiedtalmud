import VerifiedTalmud.Catalog
/-! 1:1:18. Keep the technical terms of the aligned translation. With the coins held fixed, encode the permitted manner of use as true. A fixed verdict for these coins alone would have to match two different results. This conclusion concerns only the contrast in this paragraph. -/
namespace Talmud.TheSameCoinInTwoUses
open Catalog

def words : List String := ["עַל", "אַסֵּימוֹן.", "הַכֹּל", "מוֹדִין", "שֶׁאֵין", "מְחַלֲלִין", "אוֹתוֹ", "עַל", "הַמָּעוֹת", "הַנְּתוּנוֹת", "לָאוֹלִיָיר.", "הָדָא", "דְתֵימַר", "כְּדֶרֶךְ", "שֶׁהֵן", "יָפִין", "אֵצֶל", "הָאוֹלִיָיר.", "אֲבָל", "כְּדֶרֶךְ", "שֶׁהֵן", "יָפִין", "אֵצֶל", "הַתֵּירְמַסָּר", "מְחַלֵּל."]

inductive Use1613 where | olearius | tremissarius deriving DecidableEq
abbrev exchange1613 (u : Use1613) := match u with | .olearius => false | .tremissarius => true

theorem textualCase (u : Use1613) :
    ((words.drop 2).take 9 = ["הַכֹּל", "מוֹדִין", "שֶׁאֵין", "מְחַלֲלִין", "אוֹתוֹ", "עַל", "הַמָּעוֹת", "הַנְּתוּנוֹת", "לָאוֹלִיָיר."] ∧
     (words.drop 18).take 7 = ["אֲבָל", "כְּדֶרֶךְ", "שֶׁהֵן", "יָפִין", "אֵצֶל", "הַתֵּירְמַסָּר", "מְחַלֵּל."]) ∧
    (exchange1613 u = true ↔ u = .tremissarius) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence  :
    ((words.drop 11).take 7 = ["הָדָא", "דְתֵימַר", "כְּדֶרֶךְ", "שֶׁהֵן", "יָפִין", "אֵצֶל", "הָאוֹלִיָיר."]) ∧
    (¬ ∃ b : Bool, ∀ u : Use1613, exchange1613 u = b) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨b,h⟩
  have he := (h .olearius).trans (h .tremissarius).symm
  exact (by decide : exchange1613 .olearius ≠ exchange1613 .tremissarius) he

end Talmud.TheSameCoinInTwoUses
