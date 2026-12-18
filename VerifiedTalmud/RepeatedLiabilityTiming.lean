import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 7:1:10. Rabbi Ezra challenges a temporal separation of two obligations.
MODEL: Contrast a liability arising only at step one with one recurring through step n. Ask whether an additional payment arising at step k falls within both obligations.
-/
namespace Talmud.RepeatedLiabilityTiming
open Catalog

def test (v : Person) (r : Prop) (k n : Nat) := v=«rabbi-ezra» ∧ (0<k ∧ k≤n ∧ (r ∨ k=1))

def attribution10 : List String := ["אָמַר", "רִבִּי", "מָנָא", "קוֹמֵי", "רִבִּי", "יוֹסֵי", "מֵעַתָּה", "הַבָּא", "עַל", "אֲחוֹתוֹ", "קְטַנָּה", "יִלְקֶה", "וִישַׁלֵּם.", "שֶׁכֵּן", "הַבָּא", "עַל", "אֲחוֹתוֹ", "בוֹגֶרֶת", "לוֹקֶה.", "חָזַר", "רִבִּי", "מָנַא", "וְאָמַר", "תַּמָּן", "חָל", "עָלָיו", "מִיתָה", "וְתַשְׁלוּמִין", "כְּאַחַת.", "בְּרַם", "הָכָא", "מֵהַחֲסִימָה", "הָרִאשׁוֹנָה", "נִתְחַיֵיב", "מַלְקוּת", "וּמִיכָּן", "וָאֵילַךְ", "לְתַשְׁלוּמִין.", "הָתִיב", "רִבִּי", "עֶזְרָא", "קוֹמֵי", "רִבִּי", "מָנָא", "הַמֵּצִית", "גְּדִישׁוּ", "שֶׁל", "חֲבֵירוֹ", "בַשַּׁבָּת", "מִשִּׁיבּוֹלֶת", "הָרִאשׁוֹנָה", "נִתְחַיֵיב", "מִיתָה", "מִיכָּן", "וְהֵילַךְ", "לְתַשְׁלוּמִין.", "וְלֵית", "אַתְּ", "אָמַר", "הָכֵין", "אֶלָּא", "עַל", "כָּל", "שִׁיבּוֹלֶת", "וְשִׁיבּוֹלֶת", "יֵשׁ", "בָּהּ", "הַתְרָיַית", "מִיתָה.", "וְאוּף", "הָכָא", "עַל", "כָּל", "חֲסִימָה", "יֵשׁ", "בָּהּ", "הַתְרָיַית", "מַכּוֹת", "(וְהַתְרָיַית", "תַּשְׁלוּמִין).", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּי", "רִבִּי", "בּוּן", "תְּרֵין", "אֲמוֹרִין", "חַד", "אָמַר", "בְּחוֹסֵם", "בִּתְרוּמָה", "בְמוּקְדָּשִׁין.", "וְחָרָנָה", "אָמַר", "בְּחוֹסֵם", "עַל", "יְדֵי", "שָׁלִיחַ.", "שָׁלִיחַ", "לוֹקֶה", "וְהוּא", "פָטוּר.", "דָּם", "יֵחָשֵׁב", "לָאִישׁ", "הַהוּא", "וְלֹא", "לִשְׁלוֹחָיו."]

def participant (p : Person) : Bool :=
  if p = «mana-terumot-payment» then decide ((attribution10.drop 0).take 4 = ["אָמַר", "רִבִּי", "מָנָא", "קוֹמֵי"]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution10.drop 3).take 3 = ["קוֹמֵי", "רִבִּי", "יוֹסֵי"]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((attribution10.drop 81).take 5 = ["רִבִּי", "יוֹסֵי", "בֵּי", "רִבִּי", "בּוּן"]) else
  false

theorem criterion (k n : Nat) :
    (participant «mana-terumot-payment» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true) ∧
    (test «rabbi-ezra» True k n ∧ ¬test «rabbi-ezra» False k n ↔ 1<k ∧ k≤n) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (k n : Nat) (_h : test «rabbi-ezra» True k n) :
    (participant «mana-terumot-payment» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true) ∧
    (test «rabbi-ezra» True (k+1) n ↔ k<n) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.RepeatedLiabilityTiming
