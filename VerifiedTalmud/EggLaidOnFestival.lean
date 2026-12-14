import VerifiedTalmud.Catalog
/-! 16:8:2. The first flag says the act is covering with a vessel, as against propping the egg. Rabbi Shimon son of Rabbi Yannai, who reports this view, has no catalog entry. On Shmuel’s view covering is permitted as well. -/
namespace Talmud.EggLaidOnFestival
open Catalog

def words : List String := ["הלכה:", "כּוֹפִין", "קְעָרָה", "עַל", "גַּבֵּי", "הַנֵּר.", "יָיבֹא", "כַיי", "דָּמַר", "רִבִּי", "שִׁמְעוֹן", "בֵּרִבִּי", "יַנַּאי.", "אֲנִי", "לֹא", "שָׁמַעְתִּי", "מֵאַבָּא.", "אֲחוֹתִי", "אָמְרָה", "לִי", "מִשְּׁמוֹ.", "בֵּיצָה", "שֶׁנּוֹלְדָה", "בְיוֹם", "טוֹב", "סוֹמְכִין", "לָהּ", "בִּשְׁבִיל", "שֶׁלֹּא", "תִּתְגַּלְגֵּל.", "אֲבָל", "אֵין", "כּוֹפִין", "עָלֶיהָ", "אֶת", "הַכֶּלִי.", "שְׁמוּאֵל", "אָמַר.", "אַף", "כּוֹפִין", "עָלֶיהָ", "אֶת", "הַכֶּלִי."]

abbrev permitted (cover likeShmuel : Bool) := !cover || likeShmuel

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 36).take 2 = ["שְׁמוּאֵל", "אָמַר."]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 30).take 6 = ["אֲבָל", "אֵין", "כּוֹפִין", "עָלֶיהָ", "אֶת", "הַכֶּלִי."]) ∧
    (permitted c false = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 38).take 5 = ["אַף", "כּוֹפִין", "עָלֶיהָ", "אֶת", "הַכֶּלִי."]) ∧
    (permitted c true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.EggLaidOnFestival
