import VerifiedTalmud.Catalog
/-! 7:4:1. Fetus, levir, betrothal. Disqualify, not feed. -/
namespace Talmud.DisqualifyButNotFeed
open Catalog

def words : List String := ["משנה:", "הָעוּבָּר", "וְהַיָּבָם", "וְהָאֵירוּסִין", "וְהַחֵרֵשׁ", "וּבֶן", "תֵּשַׁע", "שָׁנִים", "וְיוֹם", "אֶחָד", "פּוֹסְלִין", "וְלֹא", "מַאֲכִילִין.", "סָפֵק", "שֶׁהוּא", "בֶן", "תֵּשַׁע", "שָׁנִים", "וְיוֹם", "אֶחָד", "סָפֵק", "שֶׁאֵינוֹ", "סָפֵק", "הֵבִיא", "שְׁתֵּי", "שְׂעָרוֹת", "סָפֵק", "שֶׁלֹּא", "הֵבִיא.", "נָפַל", "הַבַּיִת", "עָלָיו", "וְעַל", "בַּת", "אָחִיו", "וְאֵין", "יָדוּעַ", "אֵי", "זֶה", "מֵהֶן", "מֵת", "רִאשׁוֹן", "צָרָתָהּ", "חוֹלֶצֶת", "וְלֹא", "מִתְיַיבֶּמֶת."]

abbrev feeds4084 : Bool := false

theorem textualCase  :
    ((words.drop 1).take 9 = ["הָעוּבָּר", "וְהַיָּבָם", "וְהָאֵירוּסִין", "וְהַחֵרֵשׁ", "וּבֶן", "תֵּשַׁע", "שָׁנִים", "וְיוֹם", "אֶחָד"]) ∧
    (feeds4084 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 3 = ["פּוֹסְלִין", "וְלֹא", "מַאֲכִילִין."]) ∧
    (feeds4084 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DisqualifyButNotFeed
