import VerifiedTalmud.Catalog
/-! 3:5:3. Is the mishna not following Beit Shammai? They disqualify a demai etrog; Beit Hillel qualify it. The flag marks Beit Shammai’s view. One should not take it, but if he took it, it is fit. The flags mark having taken it and being in Jerusalem. -/
namespace Talmud.DemaiEtrogNotLikeBeitShammai
open Catalog

def words : List String := ["רִבִּי", "יַעֲקֹב", "דְּרוֹמִיָיא", "בָעֵי.", "מַתְנִיתָא", "דְלָא", "כְבֵית", "שַׁמַּי.", "דְּתַנִּינָן.", "וְשֶׁלְדְּמַאי", "בֵּית", "שַׁמַּי", "פּוֹסְלִין", "וּבֵית", "הִלֵּל", "מַכְשִׁירִין.", "וְשֶׁלְמַעֲשֵׂר", "שֵׁינִי", "בִּירוּשָׁלַםִ", "לֹא", "יִטּוֹל.", "וְאִם", "נָטַל", "כָּשֵׁר."]

abbrev fitDemai (shammai : Bool) := !shammai
abbrev fitSecondTithe (took inJerusalem : Bool) := took || !inJerusalem

def inPassage (p : Person) : Bool :=
  if p = «rebbi-jacob-the-southerner» then decide ((words.drop 0).take 3 = ["רִבִּי", "יַעֲקֹב", "דְּרוֹמִיָיא"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-jacob-the-southerner» = true ∧
     (words.drop 4).take 3 = ["מַתְנִיתָא", "דְלָא", "כְבֵית"]) ∧
    (fitDemai true = false ∧ fitDemai false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t j : Bool) :
    (inPassage «rebbi-jacob-the-southerner» = true ∧
     (words.drop 19).take 4 = ["לֹא", "יִטּוֹל.", "וְאִם", "נָטַל"]) ∧
    (fitSecondTithe t j = false ↔ t = false ∧ j = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases j <;> decide

end Talmud.DemaiEtrogNotLikeBeitShammai
