import VerifiedTalmud.Catalog
/-! 8:3:36. Kind 0 is the dog (Rebbi Meïr), kind 1 the snake (Rebbi Joshua ben Levi). The flags mark that the dog had watched the snake eat from the milk and that the shepherds came to eat it later. It barked only with both. -/
namespace Talmud.DogAndSnakeAsTheEnemy
open Catalog

def words : List String := ["כְּתִיב", "בִּרְצוֹת", "יי", "דַּרְכֵי", "אִישׁ", "גַּם", "אוֹיְבָיו", "יַשְׁלִים", "אִתּוֹ.", "רִבִּי", "מֵאִיר", "אוֹמֵר", "זֶה", "הַכֶּלֶב.", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "אוֹמֵר", "זֶה", "הַנָּחָשׁ.", "רְעַיָיא", "חָלְבוֹן", "חָלָב", "וְאָתָא", "חִיוְיָא", "וְאָכַל", "מִינֵיהּ", "וַהֲוָה", "כַלְבָּא", "מִיסְתַּכֵּל", "בֵּיהּ.", "כַּד", "אָתוּן", "יֵיכְלוּן", "מִישְׁרֵי", "נָבַח", "בְהוֹן", "וְלֹא", "אִתְבּוֹנְנוֹן", "בְּסוֹפָא", "אָכַל", "וּמִית.", "חַד", "בַּר", "נַשׁ", "עֲבַד", "תּוֹם", "שְׁחִיק", "גַּו", "בֵּייתֵיהּ", "וְאָתָא", "חִיוִא", "דְטוּר", "וְאָכִיל", "מִינֵיהּ", "וַהֲוָה", "חִיוִי", "דְבַיִת", "מִסְתַּכֵּל", "בֵּיהּ", "אָתוּן", "בְּנֵי", "בֵייתֵיהּ", "מֵיכַל", "מִינֵיהּ.", "מִישְׁרֵי", "מְתַרְתֵּר", "עֲלֵיהוֹן", "עָפָר", "וְלָא", "אִיתְבּוֹנְנוֹן", "וְקָלַק", "גַּרְמֵיהּ", "גַּוֵויהּ.", "חַד", "בַּר", "נַשׁ", "זְמִין", "חַד", "רַבָּן", "וְאַייתִיב", "כַּלְבָּא", "גַּבֵּיהּ.", "אָמַר", "לֵיהּ", "בִיזָּיוֹן", "אֲנָא", "חַיָיב", "לָךְ.", "אָמַר", "לֵיהּ", "רִבִּי", "טִיבוֹ", "אֲנָא", "מְשַׁלֵּם", "לֵיהּ.", "שַׁבְיָין", "עֲלוֹן", "לְקַרְתָּא", "עָאַל", "חַד", "מִינְהוֹן", "בְּעָא", "מִינְסַב", "אִיתְּתִי", "וְאָכַל", "בֵיצָיו."]

abbrev enemy (p : Person) : Nat := if p = «rabbi-meir» then 0 else 1
abbrev warned (watched ateLater : Bool) : Bool := watched && ateLater

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 9).take 2 = ["רִבִּי", "מֵאִיר"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 14).take 4 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 9).take 4 = ["רִבִּי", "מֵאִיר", "אוֹמֵר", "זֶה"]) ∧
    (enemy «rabbi-meir» = 0 ∧ enemy «rabbi-yehoshua-b-levi» = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w l : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 35).take 3 = ["מִישְׁרֵי", "נָבַח", "בְהוֹן"]) ∧
    (warned w l = true ↔ w = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases l <;> decide

end Talmud.DogAndSnakeAsTheEnemy
