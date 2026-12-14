import VerifiedTalmud.Catalog
/-! 6:8:2. The flags mark a permitted use of the public way and the Sages’ view. A tradition exempts the owner because he had permission; the Sages hold him liable either way. The same flags. The Sages hold liable even one who builds a sukkah at the door of his shop during the festival, though that is permitted. The tannaitic tradent, written רבי יודן, is not modeled. -/
namespace Talmud.HanukkahLampAndSukkotStalls
open Catalog

def words : List String := ["הלכה:", "גֵּץ", "הַיּוֹצֵא", "מִתַּחַת", "הַפַּטִּישׁ", "כול׳.", "תַּנִּי", "רִבִּי", "יוּדָן.", "בְּנֵר", "חֲנוּכָּה", "פָטוּר", "מִפְּנֵי", "שֶׁהוּא", "רְשׁוּת.", "וַחֲכָמִים", "אוֹמְרִין.", "בֵּין", "כָּךְ", "וּבֵין", "כָּךְ", "חַיָיב.", "כְּגוֹן", "אֵילּוּ", "שֶׁהֵן", "עוֹשִׂין", "סוּכּוֹת", "בְּפִיתְחֵי", "חֲנוּיוֹתֵיהֶם", "בֶּחָג", "מִפְּנֵי", "שֶׁהוּא", "רְשׁוּת", "וּבָא", "אַחֵר", "וְהוּזַּק", "בָּהֶן", "חַיָיב."]

abbrev liableFor (permitted sagesView : Bool) := !permitted || sagesView

theorem textualCase (s : Bool) :
    ((words.drop 9).take 5 = ["בְּנֵר", "חֲנוּכָּה", "פָטוּר", "מִפְּנֵי", "שֶׁהוּא"]) ∧
    (liableFor true false = false ∧ liableFor false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 17).take 5 = ["בֵּין", "כָּךְ", "וּבֵין", "כָּךְ", "חַיָיב."]) ∧
    (liableFor true true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.HanukkahLampAndSukkotStalls
