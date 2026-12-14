import VerifiedTalmud.Catalog
/-! 2:3:19. The flags record being pure and being clean when called to the house of God. The flags record cleanness at birth and at death. -/
namespace Talmud.CleanAtBirthAndDeath
open Catalog

def words : List String := ["רִבִּי", "יַעֲקֹב", "בַּר", "אַבַּיי", "בְּשֵׁם", "רִבִּי", "אָחָא", "שְׁמוֹר", "רַגְלְךָ", "כַּאֲשֶׁר", "תֵּלֵךְ", "אֶל", "בֵּית", "הָאֱלֹהִים", "שְׁמוֹר", "עַצְמְךָ", "כְּשֶׁתְּהֵא", "נִקְרָא", "אֶל", "בֵּית", "הָאֱלֹהִים", "שֶׁתְּהֵא", "טָהוֹר", "וְנָקִי.", "אָמַר", "רִבִּי", "אַבָּא", "יְהִי", "מְקוֹרְךָ", "בָרוּךְ.", "יְהִי", "מִקְרָאֵךָ", "לַקֶּבֶר", "בָּרוּךְ.", "אָמַר", "רִבִּי", "בְּרֶכְיָה", "עֵת", "לָלֶדֶת", "וְעֵת", "לָמוּת.", "אַשְרֵי", "אָדָם", "שֶׁשְּׁעַת", "מִיתָתוֹ", "כִשְׁעַת", "לֵידָתוֹ.", "מַה", "שְׁעַת", "לֵידָתוֹ", "נָקִי", "כַּךְ", "בִּשְׁעַת", "מִיתָתוֹ", "יְהֵא", "נָקִי."]

abbrev guarded (pure clean : Bool) := pure && clean
abbrev fortunate (birthClean deathClean : Bool) := birthClean == deathClean

def inPassage (p : Person) : Bool :=
  if p = «rebbi-jacob-b-abbaya» then decide ((words.drop 1).take 3 = ["יַעֲקֹב", "בַּר", "אַבַּיי"]) else
  if p = «rabbi-abba» then decide ((words.drop 26).take 1 = ["אַבָּא"]) else
  if p = «rabbi-berekhyah» then decide ((words.drop 36).take 1 = ["בְּרֶכְיָה"]) else
  false

theorem textualCase (p c : Bool) :
    (inPassage «rebbi-jacob-b-abbaya» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «rabbi-berekhyah» = true ∧
     (words.drop 21).take 3 = ["שֶׁתְּהֵא", "טָהוֹר", "וְנָקִי."]) ∧
    (guarded p c = true ↔ p = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases c <;> decide

theorem consequence (b d : Bool) :
    (inPassage «rebbi-jacob-b-abbaya» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «rabbi-berekhyah» = true ∧
     (words.drop 47).take 9 = ["מַה", "שְׁעַת", "לֵידָתוֹ", "נָקִי", "כַּךְ", "בִּשְׁעַת", "מִיתָתוֹ", "יְהֵא", "נָקִי."]) ∧
    (fortunate b d = true ↔ b = d) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases d <;> decide

end Talmud.CleanAtBirthAndDeath
