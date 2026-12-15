import VerifiedTalmud.Catalog
/-! 7:2:1. Numbering the list in order (first fruits, ḥalîṣah, blessings and curses, priestly blessing, High Priest’s benedictions, the king’s portion, the heifer, the priest anointed for war) gives eight items; there is no ninth. “Answering” is said of the Levites in the holy language; the same word for the first-fruits declaration carries the same rule. Flags: the other passage requires Hebrew; the same word is used. -/
namespace Talmud.SaidInTheHolyLanguage
open Catalog

def words : List String := ["משנה:", "וְאֵילּוּ", "נֶאֱמָרִין", "בְּלָשׁוֹן", "הַקֹּדֶשׁ.", "מִקְרָא", "הַבִּיכּוּרִים", "וַחֲלִיצָה", "בְּרָכוֹת", "וּקְלָלוֹת", "בִּרְכַּת", "כֹּהֲנִים", "וּבִרְכַת", "כֹּהֵן", "גָּדוֹל", "וּפָרָשַׁת", "הַמֶּלֶךְ", "וּפָרָשַׁת", "עֶגְלָה", "עֲרוּפָה", "וּמְשׁוּחַ", "מִלְחָמָה", "בְּשָׁעָה", "שֶׁהוּא", "מְדַבֵּר", "אֶל", "הָעָם.", "מִקְרָא", "הַבִּיכּוּרִים", "כֵּיצַד.", "וְעָנִיתָ", "וְאָמַרְתָּ", "לִפְנֵי", "יי", "אֱלֹהֶיךָ", "וּלְהַלָּן", "הוּא", "אוֹמֵר", "וְעָנוּ", "הַלְוִיִּם", "וְאָמְרוּ", "אֶל", "כָּל", "אִישׁ", "יִשְׂרָאֵל", "קוֹל", "רָם.", "מָה", "עֲנִיָיה", "הָאֲמוּרָה", "לְהַלָּן", "בְּלְשׁוֹן", "הַקֹּדֶשׁ", "אַף", "כָּאן", "בִּלְשׁוֹן", "הַקֹּדֶשׁ.", "חֲלִיצָה", "כֵיצַד.", "וְעָנְתָה", "וְאָמְרָה", "כָּכָה", "יֵעָשֶׂה", "לָאִישׁ", "וּלְהַלָּן", "הוּא", "אוֹמֵר", "וְעָנוּ", "הַלְוִיִּם", "וְאָמְרוּ", "מָה", "עֲנִיָיה", "הָאֲמוּרָה", "לְהַלָּן", "בִּלְשׁוֹן", "הַקֹּדֶשׁ", "אַף", "כָּאן", "בִּלְשׁוֹן", "הַקֹּדֶשׁ.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "וְעָנְתָה", "וְאָמְרָה", "כָּכָה", "עַד", "שֶׁתֹּאמַר", "בַּלָּשׁוֹן", "הַזֶּה."]

abbrev listedHoly (item : Nat) : Bool := decide (1 ≤ item ∧ item ≤ 8)
abbrev inHoly (thereHoly sameWord : Bool) : Bool := thereHoly && sameWord

theorem textualCase  :
    ((words.drop 1).take 4 = ["וְאֵילּוּ", "נֶאֱמָרִין", "בְּלָשׁוֹן", "הַקֹּדֶשׁ."]) ∧
    (listedHoly 1 = true ∧ listedHoly 8 = true ∧ listedHoly 9 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    ((words.drop 47).take 6 = ["מָה", "עֲנִיָיה", "הָאֲמוּרָה", "לְהַלָּן", "בְּלְשׁוֹן", "הַקֹּדֶשׁ"]) ∧
    (inHoly true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.SaidInTheHolyLanguage
