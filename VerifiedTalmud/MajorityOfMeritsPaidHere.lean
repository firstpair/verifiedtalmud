import VerifiedTalmud.Catalog
/-! 10:1:4. The first flag marks a majority of merits, the second that the account settled in this world is his transgressions. With a majority of merits his few transgressions are paid here, so his full reward waits for the Future World. With a majority of transgressions the reward for his few merits is given here, so that he pays fully in the Future World: what is settled here is not his transgressions. -/
namespace Talmud.MajorityOfMeritsPaidHere
open Catalog

def words : List String := ["רוּבּוֹ", "זְכִיּוֹת", "וּמִיעוּטוֹ", "עֲבֵירוֹת", "נִפְרָעִין", "מִמֶּנּוּ", "מִיעוּט", "עֲבֵירוֹת", "קַלּוֹת", "שֶׁיֵּשׁ", "בְּיָדוֹ", "בָּעוֹלָם", "הַזֶּה", "כְּדֵי", "לִיתֵּן", "לוֹ", "שְׂכָרוֹ", "מִשָּׁלֵם", "לְעָתִיד", "לָבוֹא.", "רוּבּוֹ", "עֲבֵירוֹת", "וּמִיעוּטוֹ", "זְכִיּוֹת", "נוֹתְנִין", "לוֹ", "שְׂכַר", "מִצְוֹת", "קַלּוֹת", "שֶׁיֵּשׁ", "בְּיָדוֹ", "בָּעוֹלָם", "הַזֶּה", "כְּדֵי", "לִיפָּרַע", "מִמֶּנּוּ", "מֻשְׁלָם", "לְעָתִיד", "לָבוֹא."]

abbrev settledHere (majorityMerits aboutSins : Bool) : Bool := majorityMerits == aboutSins

theorem textualCase (s : Bool) :
    ((words.drop 0).take 4 = ["רוּבּוֹ", "זְכִיּוֹת", "וּמִיעוּטוֹ", "עֲבֵירוֹת"]) ∧
    (settledHere true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 20).take 4 = ["רוּבּוֹ", "עֲבֵירוֹת", "וּמִיעוּטוֹ", "זְכִיּוֹת"]) ∧
    (settledHere false s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.MajorityOfMeritsPaidHere
