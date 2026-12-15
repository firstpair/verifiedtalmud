import VerifiedTalmud.Catalog
/-! 3:9:1. First flag: they looked upward; second: they subjected their hearts to their Father in Heaven. Then they were healed; otherwise they wasted away. First flag: the person was bitten; second: the snake decides life and death. The mishna denies the second, so the snake never kills of itself. -/
namespace Talmud.LookingUpwardAtTheSerpent
open Catalog

def words : List String := ["משנה:", "כַּיּוֹצֵא", "בוֹ", "וַיֹּאמֶר", "ה׳", "אֶל", "מֹשֶׁה", "עֲשֵׁה", "לְךָ", "שָׂרָף", "וְשִׂים", "אֹתוֹ", "עַל", "נֵס", "וגו׳.", "וְכִי", "נָחָשׁ", "מֵמִית", "וּמְחַיֶיה.", "כָּל", "זְמַן", "שֶׁיִּשְׂרָאֵל", "מִסְתַּכְּלִין", "כְּלַפֵּי", "לְמַעְלָן", "וּמְשַׁעְבְּדִין", "אֶת", "לִיבָּן", "לַאֲבִיהֶן", "שֶׁבַּשָּׁמַיִם", "הָיוּ", "מִתְרַפְּאִין", "וְאִם", "לָאו", "הָיוּ", "נִמּוֹקִין."]

abbrev healed (lookedUp subjugatedHeart : Bool) : Bool := lookedUp && subjugatedHeart
abbrev snakeKills (bitten : Bool) (snakeDecides : Bool) : Bool := bitten && snakeDecides

theorem textualCase (s : Bool) :
    ((words.drop 19).take 13 = ["כָּל", "זְמַן", "שֶׁיִּשְׂרָאֵל", "מִסְתַּכְּלִין", "כְּלַפֵּי", "לְמַעְלָן", "וּמְשַׁעְבְּדִין", "אֶת", "לִיבָּן", "לַאֲבִיהֶן", "שֶׁבַּשָּׁמַיִם", "הָיוּ", "מִתְרַפְּאִין"]) ∧
    (healed true true = true ∧ healed true false = false ∧ healed false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (b : Bool) :
    ((words.drop 15).take 3 = ["וְכִי", "נָחָשׁ", "מֵמִית"]) ∧
    (snakeKills b false = false ∧ snakeKills true true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.LookingUpwardAtTheSerpent
