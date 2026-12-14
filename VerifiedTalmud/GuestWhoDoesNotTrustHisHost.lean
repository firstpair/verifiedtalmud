import VerifiedTalmud.Catalog
/-! 7:1:1. Only when he does not trust his host with tithes and will eat on the Sabbath, when he cannot separate; the first flag marks trust, the second the Sabbath. The heave of the tithe is a tenth of the tithe; the tithe is modeled as ten units. -/
namespace Talmud.GuestWhoDoesNotTrustHisHost
open Catalog

def words : List String := ["משנה:", "הַמַּזְמִין", "אֶת", "חֲבֵירוֹ", "שֶׁיֹּאכַל", "אֶצְלוֹ", "וְהוּא", "אֵינוֹ", "מַאֲמִינוֹ", "עַל", "הַמַּעְשְׂרוֹת.", "אוֹמֵר", "מֵעֶרֶב", "שַׁבָּת", "מַה", "שֶׁאֲנִי", "עָתִיד", "לְהַפְרִישׁ", "לְמָחָר", "הֲרֵי", "הוּא", "מַעֲשֵׂר", "וּשְׁאָר", "מַעְשֵׂר", "סָמוּךְ", "לוֹ.", "זֶה", "שֶׁעָשִׂיתִי", "מַעֲשֵׂר", "עָשׂוּי", "תְּרוּמַת", "מַעֲשֵׂר", "עָלָיו", "וּמַעֲשֵׂר", "שֵׁנִי", "בִצְפוֹנוֹ", "וּבִדְרוֹמוֹ", "וּמְחוּלָּל", "עַל", "הַמָּעוֹת."]

abbrev needsStipulation (trustsHost onShabbat : Bool) := !trustsHost && onShabbat
abbrev heave (tithe : Nat) : Nat := tithe / 10

theorem textualCase (s : Bool) :
    ((words.drop 6).take 4 = ["וְהוּא", "אֵינוֹ", "מַאֲמִינוֹ", "עַל"]) ∧
    (needsStipulation false s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (tithe : Nat) :
    ((words.drop 29).take 4 = ["עָשׂוּי", "תְּרוּמַת", "מַעֲשֵׂר", "עָלָיו"]) ∧
    (tithe = 10 → heave tithe = 1) := by
  refine ⟨by decide, ?_⟩
  unfold heave
  omega

end Talmud.GuestWhoDoesNotTrustHisHost
