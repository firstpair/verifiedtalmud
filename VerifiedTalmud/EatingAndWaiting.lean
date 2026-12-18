import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 7:5:4. The example answered to Yonah distinguishes immediate permission for teruma from the separate three-month wait. -/
namespace Talmud.EatingAndWaiting
open Catalog

def elapsed (p : Person) (food : Bool) (months : Nat) : Prop :=
  p = «rabbi-yonah» ∧ (food = true ∨ 3 ≤ months)
def attribution4 : List String := ["רִבִּי", "בָּא", "בְשֵׁם", "רִבִּי", "אַבָּא", "בַּר", "יִרְמְיָה.", "אֲנוּסָה", "אֵינָהּ", "צְרִיכָה", "לְהַמְתִּין", "שְׁלֹשָׁה", "חֳדָשִׁים.", "אָמְרָהּ", "רִבִּי", "יוֹנָה", "קוֹמֵי", "רִבִּי", "יוֹסֵה.", "אָמַר", "לֵיהּ.", "לֹא", "תְקַבֵּל", "עָלָיו.", "קַל", "הוּא", "בַאֲכִילָת", "תְּרוּמָה.", "אִילּוּ", "בַּת", "כֹּהֵן", "שֶׁנִּישֵּׂאת", "לְיִשְׂרָאֵל", "וְהָלַךְ", "בַּעֲלָהּ", "לִמְדִינַת", "הַיָּם", "וְשָׁמְעָה", "עָלָיו", "שֶׁמֵּת", "שֶׁמָּא", "אֵינָהּ", "אוֹכֶלֶת", "בַּתְּרוּמָה", "מִיָּד.", "וּלְעִנְיַין", "הָעוּבָּר", "צְרִיכָה", "לְהַמְתִּין", "שְׁלֹשָׁה", "חֳדָשִׁים."]

def participant (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((attribution4.drop 0).take 2 = ["רִבִּי", "בָּא"]) else
  if p = «rebbi-abba-b-jeremiah» then decide ((attribution4.drop 3).take 4 = ["רִבִּי", "אַבָּא", "בַּר", "יִרְמְיָה."]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution4.drop 17).take 2 = ["רִבִּי", "יוֹסֵה."]) else
  false

theorem divergence (m : Nat) : (participant «rabbi-abba» = true ∧
     participant «rebbi-abba-b-jeremiah» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    ((elapsed «rabbi-yonah» true m ∧ ¬ elapsed «rabbi-yonah» false m) ↔ m < 3) := by
  refine ⟨by decide, ?_⟩
  simp [elapsed]
theorem convergence (m : Nat) : (participant «rabbi-abba» = true ∧
     participant «rebbi-abba-b-jeremiah» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    ((elapsed «rabbi-yonah» true m ↔ elapsed «rabbi-yonah» false m) ↔ 3 ≤ m) := by
  refine ⟨by decide, ?_⟩
  simp [elapsed]

end Talmud.EatingAndWaiting
