import VerifiedTalmud.Catalog
/-! 1:2:19. A true flag marks the passage of inheritance and a false flag designation of the maidservant. His rule is that wherever a brother is treated like a son, a grandson is too. The rabbis of Caesarea cite the passage of impurity, where the first holds and the second fails. -/
namespace Talmud.GrandsonAsSon
open Catalog

def words : List String := ["וְאִם", "לִבְנוֹ", "יִיעָדֶנָּה.", "וְאֵינוֹ", "מְיָיעֲדָהּ", "לְבֶן", "בְּנוֹ.", "שְׁמוּאֵל", "בַּר", "אַבָּא", "בְּעָא", "קוֹמֵה", "רִבִּי", "זְעִירָא.", "בְּפָרָשַׁת", "נְחָלוֹת", "אַתְּ", "עֲבִיד", "בֶּן", "בֵּן", "כְּבֵן", "וְהָכָא", "לֵית", "אַתְּ", "עֲבִיד", "בֶּן", "בֵּן", "כְּבֵן.", "אָמַר", "רִבִּי", "זְעִירָא.", "מָאן", "דְּאָמַר", "לִי", "הָדָא", "מִילְּתָא", "אֲנָא", "מַשְׁקֶי", "לֵיהּ", "קוֹנְדִּיטוֹן.", "הָתִיב", "רִבִּי", "נָחוּם.", "הֲרֵי", "פָּרָשַׁת", "נְחָלוֹת.", "הֲרֵי", "עָשִׂיתָה", "אָח", "כְּבֵן", "וּשְׁאָר", "כָּל", "הַקְּרוֹבִין", "כְּבֵן", "אַתְּ", "עוֹשֶׂה", "בֶּן", "בֵּן", "כְּבֵן.", "וְכָאן", "שֶׁלֹּא", "עָשִׂיתָ", "אָח", "כְּבֵן", "וּשְׁאָר", "כָּל", "הַקְּרוֹבִין", "כְּבֵן", "אֵין", "אַתְּ", "עוֹשֶׂה", "בֶּן", "בֵּן", "כְּבֵן.", "מְתִיבִין", "רַבָּנִין", "דְּקַיסָרִין.", "הֲרֵי", "פָּרָשַׁת", "הַטּוּמְאָה.", "הֲרֵי", "עָשִׂיתָ", "אָח", "כְּבֵן", "וּשְׁאָר", "כָּל", "הַקְּרוֹבִין", "כְּבֵן.", "וְאֵין", "אַתְּ", "עוֹשֶׂה", "בֶּן", "בֵּן", "כְּבֵן.", "אָמְרִין.", "אֲזִיל", "קוֹנְדִּיטוֹן."]

abbrev grandsonAsSon (inheritance : Bool) := inheritance
abbrev replyHolds (brotherAsSon grandsonCounts : Bool) := !brotherAsSon || grandsonCounts

def inPassage (p : Person) : Bool :=
  if p = «rav-shmuel-b-abba» then decide ((words.drop 7).take 3 = ["שְׁמוּאֵל", "בַּר", "אַבָּא"]) else
  if p = «rav-zera» then decide ((words.drop 13).take 1 = ["זְעִירָא."]) else
  if p = «rebbi-nahum» then decide ((words.drop 42).take 1 = ["נָחוּם."]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-shmuel-b-abba» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rebbi-nahum» = true ∧
     (words.drop 14).take 14 = ["בְּפָרָשַׁת", "נְחָלוֹת", "אַתְּ", "עֲבִיד", "בֶּן", "בֵּן", "כְּבֵן", "וְהָכָא", "לֵית", "אַתְּ", "עֲבִיד", "בֶּן", "בֵּן", "כְּבֵן."]) ∧
    (grandsonAsSon a ≠ grandsonAsSon b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (b g : Bool) :
    (inPassage «rav-shmuel-b-abba» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rebbi-nahum» = true ∧
     (words.drop 77).take 3 = ["הֲרֵי", "פָּרָשַׁת", "הַטּוּמְאָה."] ∧
     (words.drop 88).take 6 = ["וְאֵין", "אַתְּ", "עוֹשֶׂה", "בֶּן", "בֵּן", "כְּבֵן."]) ∧
    (replyHolds b g = false ↔ b = true ∧ g = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases g <;> decide

end Talmud.GrandsonAsSon
