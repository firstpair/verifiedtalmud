import VerifiedTalmud.Catalog
/-! 1:5:19. A true flag selects Rabbi’s practice and a false one that of Rabbi Ḥiyya the Great. Both end with the blessings gathered over the cup. They agree in every step only when the same practice is selected. -/
namespace Talmud.HavdalahScatterGather
open Catalog

def words : List String := ["הָתִיבוּן", "הֲרֵי", "הַבְדָּלָה.", "שַׁנְיָיא", "הִיא.", "דָּמַר", "רִבִּי", "בָּא", "בַּר", "זַבְדָּא", "רִבִּי", "הָיָה", "מְפַזְּרָן", "וְחוֹזַר", "וְכוֹלְלָן", "עַל", "הַכּוֹס.", "רִבִּי", "חִיָיא", "רַבָּא", "הָיָה", "מְכַנְּסָן."]

abbrev saidSeparately (rabbi : Bool) := rabbi
abbrev saidTogether (_rabbi : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-zavida» then decide ((words.drop 7).take 3 = ["בָּא", "בַּר", "זַבְדָּא"]) else
  if p = «rabi» then decide ((words.drop 10).take 2 = ["רִבִּי", "הָיָה"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 18).take 2 = ["חִיָיא", "רַבָּא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rebbi-abba-b-zavida» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 10).take 7 = ["רִבִּי", "הָיָה", "מְפַזְּרָן", "וְחוֹזַר", "וְכוֹלְלָן", "עַל", "הַכּוֹס."]) ∧
    (saidSeparately r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rebbi-abba-b-zavida» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 17).take 5 = ["רִבִּי", "חִיָיא", "רַבָּא", "הָיָה", "מְכַנְּסָן."]) ∧
    ((saidSeparately a = saidSeparately b ∧ saidTogether a = saidTogether b) ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.HavdalahScatterGather
