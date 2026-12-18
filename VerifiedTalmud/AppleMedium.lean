import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AppleMedium
open Catalog
set_option autoImplicit false

def souring (p : Person) (j y c : Prop) := p=«rabbi-yose-b-chanina» ∧ (y ∧ (c ↔ ¬j))

def attribution5 : List String := ["תַּמָּן", "תַּנִּינָן.", "תַּפּוּחַ", "שֶׁרִיסְּקוֹ", "וּנְתָנוֹ", "לְתוֹךְ", "עִיסָּה", "וְחִימְּצָהּ.", "הֲרֵי", "זוֹ", "אֲסוּרָה.", "[שְׂעוֹרִין", "שֶׁנָּפְלוּ", "לְתוֹךְ", "הַבּוֹר", "שֶׁל", "מַיִם.", "אַף", "עַל", "פִּי", "שֶׁהִבְאִישׁוּ", "מֵימָיו.", "מוּתָּרִין.]", "תַּנֵּי.", "רִבִּי", "יוֹסֵי", "אוֹמֵר.", "מוּתָּר.", "רִבִּי", "אָחָא", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹסֵה", "בַּר", "חֲנִינָה.", "מַה", "פְלִיגִין.", "בּמְחַמֵּץ", "בְּמֵימָיו.", "אֲבָל", "בִּמְחַמֵּץ", "בְּגוּפוֹ", "דִּבְרֵי", "הַכֹּל", "מוּתָּר.", "רִבִּי", "יוֹסֵי", "כְדַעְתֵּיהּ.", "כְּמַה", "דוּ", "אָמַר", "תַּמָּן.", "אֵין", "תַּבְשִׁילוֹ", "תַבְשִׁיל", "בָּרוּר.", "כָּךִ", "הוּא", "אָמַר", "הָכָא.", "אֵין", "חִמֻּצוֹ", "חָמֵץ", "בָּרוּר."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((attribution5.drop 24).take 3 = ["רִבִּי", "יוֹסֵי", "אוֹמֵר."]) else
  if p = «rav-aha» then decide ((attribution5.drop 28).take 2 = ["רִבִּי", "אָחָא"]) else
  if p = «rabbi-abahu» then decide ((attribution5.drop 30).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  false

theorem cause (j y c : Prop) (h : souring «rabbi-yose-b-chanina» j y c) : (participant «rabbi-yose-b-chalafta» = true ∧
     participant «rav-aha» = true ∧
     participant «rabbi-abahu» = true) ∧
    ((j ↔ ¬(y ↔ c)) ∧ (c → y)) := by
  refine ⟨by decide, ?_⟩
  unfold souring at *
  grind

theorem switch (j y c : Prop) (h : souring «rabbi-yose-b-chanina» j y c) : (participant «rabbi-yose-b-chalafta» = true ∧
     participant «rav-aha» = true ∧
     participant «rabbi-abahu» = true) ∧
    (souring «rabbi-yose-b-chanina» (¬j) y (¬c) ∧ ¬souring «rabbi-yose-b-chanina» (¬j) (¬y) c) := by
  refine ⟨by decide, ?_⟩
  unfold souring at *
  grind

end Talmud.AppleMedium
