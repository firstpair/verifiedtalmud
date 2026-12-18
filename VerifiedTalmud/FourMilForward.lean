import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 2:1:13. The rule reported in the name of Resh Lakish reaches four mil for ḥalla and handwashing. A positive distance ahead falls outside it only past four. Rabbi Abbahu reports Rabbi Yose ben Ḥanina’s directional qualification. Only positive distances through four mil distinguish the two directions. -/
namespace Talmud.FourMilForward
open Catalog

def words : List String := ["רִבִּי", "יוֹסֵי", "בְשֵׁם", "רִבִּי", "שַׁבָּתַי", "רִבִּי", "חִיָיה", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "לַחַלָּה", "וְלִנְטִילַת", "יָדַיִם", "אָדָם", "מְהַלֵּךְ", "אַרְבָעַת", "מִילִין.", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה", "הֲדָא", "דַתֵימַר", "לְפָנָיו", "אֲבָל", "לַאֲחָרָיו", "אֵין", "מַטְרִיחִין", "עָלָיו."]

def walk (forward : Bool) (d : Nat) := forward = true ∧ 0 < d ∧ d ≤ 4

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 8).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  if p = «rabbi-abahu» then decide ((words.drop 19).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 22).take 4 = ["רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 0).take 3 = ["רִבִּי", "יוֹסֵי", "בְשֵׁם"]) else
  if p = «rabbi-shabbetai» then decide ((words.drop 3).take 2 = ["רִבִּי", "שַׁבָּתַי"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 5).take 2 = ["רִבִּי", "חִיָיה"]) else
  false

theorem textualCase (d : Nat) :
    (participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-shabbetai» = true ∧
     participant «rabbi-chiyya» = true) ∧
    ((inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 12).take 7 = ["לַחַלָּה", "וְלִנְטִילַת", "יָדַיִם", "אָדָם", "מְהַלֵּךְ", "אַרְבָעַת", "מִילִין."]) ∧
    (0 < d → (¬walk true d ↔ 4 < d))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [walk]
  omega

theorem consequence (d : Nat) :
    (participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-shabbetai» = true ∧
     participant «rabbi-chiyya» = true) ∧
    ((inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 26).take 8 = ["הֲדָא", "דַתֵימַר", "לְפָנָיו", "אֲבָל", "לַאֲחָרָיו", "אֵין", "מַטְרִיחִין", "עָלָיו."]) ∧
    ((walk true d ∧ ¬walk false d) ↔ 0 < d ∧ d ≤ 4)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [walk]

end Talmud.FourMilForward
