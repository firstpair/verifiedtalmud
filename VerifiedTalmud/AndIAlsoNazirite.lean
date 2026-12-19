import VerifiedTalmud.Catalog
/-! 4:1:1. All Nazirites. The flag says whether the first was released. -/
namespace Talmud.AndIAlsoNazirite
open Catalog

def words : List String := ["משנה:", "מִי", "שֶׁאָמַר", "הֲרֵינִי", "נָזִיר", "וְשָׁמַע", "חֲבֵירוֹ", "וְאָמַר", "וַאֲנִי", "וַאֲנִי", "וַאֲנִי", "כּוּלָּן", "נְזִירִין.", "הוּתַּר", "הָרִאשׁוֹן", "הוּתְּרוּ", "כוּלָּן", "הוּתַּר", "הָאַחֲרוֹן", "הָאַחֲרוֹן", "מוּתָּר", "וְכוּלָּן", "אֲסוּרִין.", "הֲרֵינִי", "נָזִיר", "וְשָׁמַע", "חֲבֵירוֹ", "וְאָמַר", "פִּי", "כְפִיו", "וּשְׂעָרִי", "כִשְׂעָרוֹ", "הֲרֵי", "זֶה", "נָזִיר.", "הֲרֵינִי", "נָזִיר", "וְשָׁמְעָה", "אִשְׁתּוֹ", "וְאָמְרָה", "וַאֲנִי", "מֵיפֵר", "אֶת", "שֶׁלָּהּ", "וְשֶׁלּוֹ", "קַיָים.", "הֲרֵינִי", "נְזִירָה", "וְשָׁמַע", "בַּעֲלָהּ", "וְאָמַר", "וַאֲנִי", "אֵינוֹ", "יָכוֹל", "לְהָפֵר."]

abbrev bound4689 (firstReleased : Bool) : Bool := !firstReleased

theorem textualCase  :
    ((words.drop 8).take 5 = ["וַאֲנִי", "וַאֲנִי", "וַאֲנִי", "כּוּלָּן", "נְזִירִין."]) ∧
    (bound4689 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 4 = ["הוּתַּר", "הָרִאשׁוֹן", "הוּתְּרוּ", "כוּלָּן"]) ∧
    (bound4689 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AndIAlsoNazirite
