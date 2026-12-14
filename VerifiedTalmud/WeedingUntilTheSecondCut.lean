import VerifiedTalmud.Catalog
/-! 9:3:5. The flags record that the leaves were removed a second time and that the owners removed them. “A second time” means two removals. -/
namespace Talmud.WeedingUntilTheSecondCut
open Catalog

def words : List String := ["רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "כֵּינִי", "מַתְנִיתָא", "עַד", "שֶׁיִּגּוֹם", "בֶּעָלִים", "וִישַׁנֶּה."]

abbrev weedingAllowed (secondCut ownersCut : Bool) := secondCut && ownersCut
abbrev permittedAfter (removals : Nat) : Prop := 2 ≤ removals

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 0).take 3 = ["רִבִּי", "אַבָּהוּ", "בְשֵׁם"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 4 = ["בְשֵׁם", "רִבִּי", "יוֹחָנָן", "כֵּינִי"]) else
  false

theorem textualCase (s o : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 3 = ["עַד", "שֶׁיִּגּוֹם", "בֶּעָלִים"]) ∧
    (weedingAllowed s o = true ↔ s = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases o <;> decide

theorem consequence (r : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 1 = ["וִישַׁנֶּה."]) ∧
    (r ≥ 2 → permittedAfter r) := by
  refine ⟨by decide, ?_⟩
  unfold permittedAfter
  omega

end Talmud.WeedingUntilTheSecondCut
