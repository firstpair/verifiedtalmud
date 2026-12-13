import VerifiedTalmud.Catalog
/-! 5:3:9. Rabbi Mana includes grandchildren with children here and Rabbi Yose does not. Only a grandchild outside the direct-child category distinguishes the two readings. Every case counted under Rabbi Yose’s narrower reading is included under Rabbi Mana’s reading. The question is confined to the present classification. -/
namespace Talmud.GrandchildrenInTheSupportQuestion
open Catalog

def words : List String := ["בְּנֵי", "בָנִים", "מָה", "הֵן.", "רִבִּי", "מָנָא", "אָמַר.", "בְּנֵי", "בָנִים", "הֲרֵי", "הֵן", "כְּבָנִים.", "רִבִּי", "יוֹסֵי", "אָמַר.", "אֵין", "בְּנֵי", "בָנִים", "כְּבָנִים.", "רִבִּי", "שְׁמוּאֵל", "בְּרֵיהּ", "דְּרִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן", "וְרִבִּי", "מַתַּנְיָיה", "הֲווֹן", "יָתְבִין.", "סָבְרִין", "מֵימַר.", "הִיא", "בְּנֵי", "בָנִים", "שֶׁכָּאן", "הִיא", "בְּנֵי", "בָנִים", "שֶׁלְּהַלָּן.", "אָמַר", "לוֹן", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "בְּנֵי", "בָנִים", "קָפְצָה", "עֲלֵיהֶן", "יְרוּשַׁת", "תּוֹרָה."]

def included (mana child grandchild : Bool) := child || (mana && grandchild)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-mana-(ii)» then decide ((words.drop 4).take 2 = ["רִבִּי", "מָנָא"]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 12).take 3 = ["רִבִּי", "יוֹסֵי", "אָמַר."]) else
  false

theorem textualCase (c g : Bool) :
    (inPassage «rabbi-mana-(ii)» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 7).take 5 = ["בְּנֵי", "בָנִים", "הֲרֵי", "הֵן", "כְּבָנִים."] ∧
     (words.drop 15).take 4 = ["אֵין", "בְּנֵי", "בָנִים", "כְּבָנִים."]) ∧
    (included true c g ≠ included false c g ↔ g = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases g <;> decide

theorem consequence (c g : Bool) :
    (inPassage «rabbi-mana-(ii)» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 0).take 4 = ["בְּנֵי", "בָנִים", "מָה", "הֵן."] ∧
     (words.drop 7).take 5 = ["בְּנֵי", "בָנִים", "הֲרֵי", "הֵן", "כְּבָנִים."]) ∧
    (included false c g = true → included true c g = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases g <;> decide

end Talmud.GrandchildrenInTheSupportQuestion
