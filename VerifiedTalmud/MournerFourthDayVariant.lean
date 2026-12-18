import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Moed Katan 3:5:11. Rabbi Yehoshua ben Levi restricts Rabbi Shimon’s extension to those outside the family headship.
MODEL: Use the bracketed fourth day rather than the variant sixth. Compare the ordinary rule with the qualified extension on days two through four alone, recording completion with the household.
-/
namespace Talmud.MournerFourthDayVariant
open Catalog

def test (v w : Person) (e h : Prop) (d : Nat) := v=«shimon-bar-yochai» ∧ w=«rabbi-yehoshua-b-levi» ∧ (2≤d ∧ d≤4 ∧ (¬h ∨ ¬e) ∧ (d<4 ∨ e))

def attribution11 : List String := ["הֲרֵי", "שֶׁבָּא", "וּמַצָא", "אֵבֶל", "בְּתוֹךְ", "בֵּיתוֹ.", "בַּשֵּׁינִי", "וּבַשְּׁלִישִׁי", "מַשְׁלִים", "עַמָּהֶן.", "בָּרְבִיעֵי", "מוֹנֶה", "לְעַצְמוֹ.", "רִבִּי", "שִׁמְעוֹן", "אוֹמֵר.", "אֲפִילוּ", "(בַּשִּׁישִׁי)", "[בָּרְבִיעִי]", "מַשְׁלִים", "עַמָּהֶן.", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "אָמַר.", "הֲלָכָה", "כְרִבִּי", "שִׁמְעוֹן", "בְּשֶׁאֵינוֹ", "גְדוֹל", "מִשְׁפָּחָה.", "אֲבָל", "אִם", "הָיָה", "גְדוֹל", "מִשְׁפָּחָה", "מוֹנֶה", "לְעַצְמוֹ.", "כְּהָדָא", "רִבִּי", "מָנָא", "הוֹרֵי", "לְרִבִּי", "אַרְמֵנִיָיא.", "מִכֵּיוָן", "שֶׁאַתְּ", "גְּדוֹל", "מִשְׁפָּחָה", "מְנֵה", "לְעַצְמָךְ.", "בְּשֶׁלֹּא", "הוּרְאוּ", "לוֹ", "רוֹב", "פָּנִים.", "אֲבָל", "אִם", "הוּרְאוּ", "לוֹ", "רוֹב", "פָּנִים", "נוֹטְלוֹ", "לַמֶּרְחָץ.", "כְּהָדָא", "רַב", "הוּנָא", "הוֹרֵי", "לַאֲחוֹי", "דְּרִבִּי", "יְהוּדָה", "בַּר", "זַבְדִּי.", "מִכֵּיוָן", "שֶׁהוּרְאוּ", "לוֹ", "רוֹב", "פָּנִים", "נוֹטְלוֹ", "לַמֶּרְחָץ."]

def participant (p : Person) : Bool :=
  if p = «mana-mourning-count» then decide ((attribution11.drop 40).take 2 = ["רִבִּי", "מָנָא"]) else
  if p = «rebbi-jacob-the-armenian» then decide ((attribution11.drop 43).take 2 = ["לְרִבִּי", "אַרְמֵנִיָיא."]) else
  if p = «rav-huna» then decide ((attribution11.drop 65).take 2 = ["רַב", "הוּנָא"]) else
  if p = «judah-bar-zavdi» then decide ((attribution11.drop 69).take 4 = ["דְּרִבִּי", "יְהוּדָה", "בַּר", "זַבְדִּי."]) else
  if p = «rebbi-abba-the-brother-of-rebbi-jehudah-b-zavdi» then decide ((attribution11.drop 68).take 5 = ["לַאֲחוֹי", "דְּרִבִּי", "יְהוּדָה", "בַּר", "זַבְדִּי."]) else
  false

theorem criterion (d : Nat) (h : Prop) :
    (participant «mana-mourning-count» = true ∧
     participant «rebbi-jacob-the-armenian» = true ∧
     participant «rav-huna» = true ∧
     participant «judah-bar-zavdi» = true ∧
     participant «rebbi-abba-the-brother-of-rebbi-jehudah-b-zavdi» = true) ∧
    (test «shimon-bar-yochai» «rabbi-yehoshua-b-levi» True h d ∧ ¬test «shimon-bar-yochai» «rabbi-yehoshua-b-levi» False h d ↔ d=4 ∧ ¬h) := by
  refine ⟨by decide, ?_⟩
  simp [test,«shimon-bar-yochai»,«rabbi-yehoshua-b-levi»] at * <;> grind

theorem boundary (d : Nat) (h : Prop) (q : test «shimon-bar-yochai» «rabbi-yehoshua-b-levi» False h d) :
    (participant «mana-mourning-count» = true ∧
     participant «rebbi-jacob-the-armenian» = true ∧
     participant «rav-huna» = true ∧
     participant «judah-bar-zavdi» = true ∧
     participant «rebbi-abba-the-brother-of-rebbi-jehudah-b-zavdi» = true) ∧
    (test «shimon-bar-yochai» «rabbi-yehoshua-b-levi» True h (d+1) ↔ ¬h) := by
  refine ⟨by decide, ?_⟩
  simp [test,«shimon-bar-yochai»,«rabbi-yehoshua-b-levi»] at * <;> grind

end Talmud.MournerFourthDayVariant
