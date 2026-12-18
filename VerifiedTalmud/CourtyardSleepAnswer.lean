import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 3:2:7. Rabbi Hiyya allows an exception to the seating ban for Davidic kings while Resh Lakish does not, and sleep may be explained by leaning.
MODEL: For a sleeping person let k denote royal status and l leaning. Model sitting and leaning as the two candidate postures. Test compatibility with the respective bans.
-/
namespace Talmud.CourtyardSleepAnswer
open Catalog

def test (v : Person) (k l : Prop) := (v=«rabbi-chiyya» ∧ (k ∨ l)) ∨ (v=«rabbi-shimon-b-lakish» ∧ l)

def attribution7 : List String := ["תַּנֵּי.", "יָשֵׁן", "טָעוּן", "טְבִילָה.", "נִתְנַמְנֵם", "טָעוּן", "קִידּוּשׁ", "יָדַיִם", "וְרַגְלַיִים.", "וְיָשֵׁן", "טָעוּן", "טְבִילָה.", "לֹא", "כֵן", "תַּנֵּי", "רִבִּי", "חִיָיה.", "לֹא", "הָיְתָה", "יְשִׁיבָה", "בָעֲזָרָה", "אֶלָּא", "לָמַלְכֵי", "בֵית", "דָּוִד", "בִּלְבַד.", "וְאָמַר", "רִבִּי", "אִמִּי", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "אַף", "לָמַלְכֵי", "בֵית", "דָּוִד", "לֹא", "הָיְתָה", "יְשִׁיבָה", "בָעֲזָרָה.", "תִּיפְתָּר", "שֶׁסָּמַךְ", "עַצְמוֹ", "לַכּוֹתֶל", "וְיָשֵׁן", "לוֹ.", "וְהָא", "כְתִיב", "וַיָּבֹא", "הַמֶּלֶךְ", "דָּוִד", "וַיֵּשֶׁב", "לִפְנֵי", "יְי.", "אָמַר", "רִבִּי", "אַיְיבוֹ", "בַּר", "נַגָּרִי.", "יִישֶׁב", "עַצְמוֹ", "בִתְפִילָּה."]

def participant (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((attribution7.drop 27).take 2 = ["רִבִּי", "אִמִּי"]) else
  if p = «king-david» then decide ((attribution7.drop 51).take 2 = ["הַמֶּלֶךְ", "דָּוִד"]) else
  if p = «rebbi-ayvu-b-naggari» then decide ((attribution7.drop 57).take 4 = ["רִבִּי", "אַיְיבוֹ", "בַּר", "נַגָּרִי."]) else
  false

theorem criterion (k l : Prop) :
    (participant «rabbi-ammi» = true ∧
     participant «king-david» = true ∧
     participant «rebbi-ayvu-b-naggari» = true) ∧
    (test «rabbi-chiyya» k l ∧ ¬test «rabbi-shimon-b-lakish» k l ↔ k ∧ ¬l) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-chiyya»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (k l : Prop) (q : test «rabbi-chiyya» k l) :
    (participant «rabbi-ammi» = true ∧
     participant «king-david» = true ∧
     participant «rebbi-ayvu-b-naggari» = true) ∧
    ((test «rabbi-chiyya» (¬k) l ↔ test «rabbi-shimon-b-lakish» k l)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-chiyya»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.CourtyardSleepAnswer
