import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 8:4:5. Jonah from Bostra articulates the inside or outside question for the partition cubit. The replies cite forty and twenty cubits.
MODEL: Treat the one cubit as included in exactly one quoted longitudinal measure. Compare clear lengths without deciding which assignment is correct.
-/
namespace Talmud.PartitionCubitLedger
open Catalog

def test (v : Person) (inside : Prop) (outer inner : Nat) := v=«rebbi-jonah-from-bostra» ∧ (inside ∧ outer=40 ∧ inner+1=20 ∨ ¬inside ∧ outer+1=40 ∧ inner=20)

def attribution5 : List String := ["רִבִּי", "חִיָיה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "שִׁשָּׁה", "סְפֵיקוֹת", "הֵן.", "הַצְּלָף", "בְּאִילָן", "כְּבֵית", "שַׁמַּי.", "כְּלֵי", "חֶרֶס", "בִּכְלֵי", "נֶתֶר", "כְּבֵית", "שַׁמַּי.", "חוּלְדַּת", "הַסְּנָאִים", "בִּשְׁרָצִים", "כְּבֵית", "שַׁמַּי.", "פּוּל", "מִצְרִי", "בִזְרָעִים.", "וְאַנְדְרוֹגִינֹס", "בָּאָדָם.", "כּוֹי", "בְּחַיָּה", "דִּבְרֵי", "הַכֹּל.", "רִבִּי", "חָמָא", "בַּר", "עוּקְבָּא", "אָמַר", "וְאַמָּה", "טְרִיקְסִין.", "מַהוּ", "וְאַמָּה", "טְרִיקְסִין", "רִבִּי", "יוֹנָה", "בוֹצְרָיָיה", "אָמַר", "טְרִיכְּסוֹן", "מַה", "מִבִּפְנִים", "מִבְּחוּץ.", "אָמַר", "רִבִּי", "יוֹסֵי", "מִן", "מַה", "דִכְתִיב", "וְאַרְבָּעִים", "בָּאַמָּה", "הָיָה", "הַבַּיִת", "הוּא", "הַהֵיכָל", "לִפְנָיי", "הָדָא", "אָמְרָה", "מִבִּפְנִים.", "אָמַר", "לֵיהּ", "רִבִּי", "מָנָא", "וְהָכְתִיב", "וַיַּעַשׂ", "אֶת", "בֵּית", "קוֹדֶשׁ", "הַקֳּדָשִׁים", "עֶשְׂרִים", "אַמָּה", "אוֹרֶךְ", "וְעֶשְׂרִים", "רוֹחָב.", "הָדָא", "אָמְרָה", "מִבְּחוּץ."]

def participant (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((attribution5.drop 0).take 2 = ["רִבִּי", "חִיָיה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution5.drop 3).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rebbi-hamai-b-uqba» then decide ((attribution5.drop 32).take 4 = ["רִבִּי", "חָמָא", "בַּר", "עוּקְבָּא"]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution5.drop 50).take 3 = ["אָמַר", "רִבִּי", "יוֹסֵי"]) else
  if p = «mana-partition-cubit» then decide ((attribution5.drop 68).take 2 = ["רִבִּי", "מָנָא"]) else
  false

theorem criterion (i : Prop) (a b : Nat) (_h : test «rebbi-jonah-from-bostra» i a b) :
    (participant «rabbi-chiyya» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rebbi-hamai-b-uqba» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «mana-partition-cubit» = true) ∧
    (a+b=59 ∧ (i ↔ b<20)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (a b c d : Nat) (_h : test «rebbi-jonah-from-bostra» True a b) (_k : test «rebbi-jonah-from-bostra» False c d) :
    (participant «rabbi-chiyya» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rebbi-hamai-b-uqba» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «mana-partition-cubit» = true) ∧
    (a=c+1 ∧ d=b+1 ∧ (a-b)=(c-d)+2) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.PartitionCubitLedger
