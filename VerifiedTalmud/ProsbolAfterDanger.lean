import VerifiedTalmud.Catalog
/-! 9:9:4. A true flag means the lender is believed on his word. The flags record the period from the danger onward and possession of the document. -/
namespace Talmud.ProsbolAfterDanger
open Catalog

def words : List String := ["רִבִּי", "חִיָיה", "בַּר", "אַבָּא", "אַשְׁכָּח", "פְּרוֹזְבּוֹלָא", "דְּרִבִּי", "יוֹנָתָן", "וַהֲוָה", "פָרִי", "מִיתַּן", "לֵיהּ.", "אֲמַר", "לֵיהּ.", "לֵית", "אֲנָא", "צְרִיךְ", "לֵיהּ.", "וְתַנֵּי", "כֵן.", "נֶאֱמָן", "הַמַּלְוֶה", "לוֹמַר.", "שְׁטָר", "זֶה", "פְרַעְתִּיו", "וּקְרַעְתִּיו.", "רִבִּי", "יִרְמְיָה", "בְשֵׁם", "רִבִּי", "חִיָיה.", "מַתְנִיתָא", "אָמְרָה", "כֵן.", "מִן", "הַסַּכָּנָה", "וָאֵילָךְ", "הָאִשָּׁה", "גּוֹבָה", "שֶׁלֹּא", "בְּגֵט", "וּבַעַל", "חוֹב", "גּוֹבֶה", "שֶׁלֹּא", "בִפְרוֹזְבּוֹל.", "וְאֶיפְשַׁר", "כֵן.", "לֹא", "פְרַעְתִּיו", "וּקְרַעְתִּיו.", "וְהָכָא", "פְרַעְתִּיו", "וּקְרַעְתִּיו."]

abbrev needsDocument (believed : Bool) := !believed
abbrev collects (afterDanger hasDocument : Bool) := afterDanger || hasDocument

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 1).take 3 = ["חִיָיה", "בַּר", "אַבָּא"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 7).take 1 = ["יוֹנָתָן"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 28).take 1 = ["יִרְמְיָה"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 14).take 4 = ["לֵית", "אֲנָא", "צְרִיךְ", "לֵיהּ."] ∧
     (words.drop 20).take 3 = ["נֶאֱמָן", "הַמַּלְוֶה", "לוֹמַר."]) ∧
    (needsDocument b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (d h : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 35).take 12 = ["מִן", "הַסַּכָּנָה", "וָאֵילָךְ", "הָאִשָּׁה", "גּוֹבָה", "שֶׁלֹּא", "בְּגֵט", "וּבַעַל", "חוֹב", "גּוֹבֶה", "שֶׁלֹּא", "בִפְרוֹזְבּוֹל."]) ∧
    (collects d h = false ↔ d = false ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases h <;> decide

end Talmud.ProsbolAfterDanger
