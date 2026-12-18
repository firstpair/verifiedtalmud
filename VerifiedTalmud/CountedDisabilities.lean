import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CountedDisabilities
open Catalog
set_option autoImplicit false

def exceptionCase (p : Person) (b s t : Prop) := p=«rabbi-yirmeyah» ∧ ((b ∧ ¬s → t) ∧ (s → ¬t))

def attribution9 : List String := ["אָמַר", "רִבִּי", "יִרְמְיָה.", "לְוִיָּה", "שֶׁזִּינָת", "אוֹכֶלֶת", "בְּמַעֲשֵׂר.", "וְתַנֵּי", "כֵן.", "לְוִיָּיה", "שֶׁנִּשְׁבֵּית", "אוֹ", "שֶׁבָּא", "עָלֶיהָ", "אֶחָד", "מִן", "הַפְּסוּלִין", "לָהּ", "לֹא", "כָל", "הֵימֶנָּה", "לְפוֹסְלָהּ.", "לְוִיִים", "הַמְזוּהָמִין", "מֵאִימָּן", "לֹא", "חָשׁוּ", "לָהֶם", "מִשּׁוּם", "רֵיחַ", "פְּסוּל.", "וְהָתַנִּינָן", "בַּת", "לֵוִי", "מִן", "הַמַּעֲשֵׂר.", "אָמַר", "רִבִּי", "יוֹסֵי.", "תִּיפְתָּר", "שֶׁבָּא", "עָלֶיהָ", "יִשְׂרָאֵל", "וְיָלְדָה", "מִמֶּנּוּ", "בֶן."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((attribution9.drop 37).take 2 = ["רִבִּי", "יוֹסֵי."]) else
  false

theorem distinguish (b s t : Prop) (h : exceptionCase «rabbi-yirmeyah» b s t) (x : b) : (participant «rabbi-yose-b-zevida» = true) ∧
    ((t ↔ ¬s) ∧ (¬t ↔ s)) := by
  refine ⟨by decide, ?_⟩
  unfold exceptionCase at *
  grind

theorem insufficient (b s t : Prop) (h : exceptionCase «rabbi-yirmeyah» b s t) (x : b) (y : t) : (participant «rabbi-yose-b-zevida» = true) ∧
    (¬s ∧ ¬exceptionCase «rabbi-yirmeyah» b s False) := by
  refine ⟨by decide, ?_⟩
  unfold exceptionCase at *
  grind

end Talmud.CountedDisabilities
