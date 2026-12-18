import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.EachParticle
open Catalog
set_option autoImplicit false

def majority (p : Person) (a b c d : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (b<a ∧ d<c)

def attribution5 : List String := ["תָּרַם", "וְהִפְרִיחָתוֹ", "הָרוּחַ.", "תַּפְלוּגְתָא", "דְרִבִּי", "יוֹחָנַן", "וּדְרִבִּי", "חֲנִינָה.", "דְּאַמַר", "רִבִּי", "חֲנִינָה.", "קוֹמֶץ", "שֶׁנְּתָנוֹ", "עַל", "גַּבֵּי", "הָאִישִׁים", "וְהִפְרִיחָתוֹ", "הָרוּחַ.", "בִּפְרִיחָה", "הָאַחֲרוֹנָה", "נִתְכַּפְּרוּ", "הַבְּעָלִים", "וְיָצְאוּ", "הַשְּׁיֵרִיים", "יְדֵי", "מְעִילָה.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "מִשֶּׁיֶּאֱחוֹז", "הָאוֹר", "בְּרוּבּוֹ.", "מָהוּ", "בְרוּבּוֹ.", "בְּרוּבּוֹ", "שֶׁלְקוֹמֶץ", "אוֹ", "בְרוֹב", "כָּל", "פְּרִידָה", "וּפְרִידָה", "אִתְאֲמָרַת.", "אָתָא", "רִבִּי", "חִזְקִיָּה", "רִבִּי", "יוֹנָה", "רִבִּי", "בָּא", "רִבִּי", "חִיָיה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "בְּרוֹב", "כָּל", "פְּרִידָה", "וּפְרִידָה", "אִיתְאֲמָרַת."]

def participant (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((attribution5.drop 8).take 3 = ["דְּאַמַר", "רִבִּי", "חֲנִינָה."]) else
  if p = «rabbi-hizkiyah» then decide ((attribution5.drop 43).take 2 = ["רִבִּי", "חִזְקִיָּה"]) else
  if p = «rabbi-yonah» then decide ((attribution5.drop 45).take 2 = ["רִבִּי", "יוֹנָה"]) else
  if p = «rabbi-abba» then decide ((attribution5.drop 47).take 2 = ["רִבִּי", "בָּא"]) else
  if p = «rabbi-chiyya» then decide ((attribution5.drop 49).take 2 = ["רִבִּי", "חִיָיה"]) else
  false

theorem whole (a b c d : Nat) (h : majority «rabbi-yochanan-b-napacha» a b c d) : (participant «rabbi-chanina-b-chama» = true ∧
     participant «rabbi-hizkiyah» = true ∧
     participant «rabbi-yonah» = true ∧
     participant «rabbi-abba» = true ∧
     participant «rabbi-chiyya» = true) ∧
    (b+d<a+c ∧ b+d+2≤a+c) := by
  refine ⟨by decide, ?_⟩
  unfold majority at *
  grind

theorem converse (n : Nat) (_h : n>0) : (participant «rabbi-chanina-b-chama» = true ∧
     participant «rabbi-hizkiyah» = true ∧
     participant «rabbi-yonah» = true ∧
     participant «rabbi-abba» = true ∧
     participant «rabbi-chiyya» = true) ∧
    (0+n<(n+1)+0 ∧ ¬majority «rabbi-yochanan-b-napacha» (n+1) 0 0 n) := by
  refine ⟨by decide, ?_⟩
  unfold majority at *
  grind

end Talmud.EachParticle
