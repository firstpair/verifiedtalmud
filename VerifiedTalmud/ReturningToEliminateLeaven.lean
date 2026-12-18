import VerifiedTalmud.Catalog
/-! 3:7:1. Time means enough for the entire detour and resumption. Distinguish an ordinary religious errand from a rescue and a discretionary journey. Rescue takes precedence and uses mental nullification. Discretionary travel requires an immediate return. -/
namespace Talmud.ReturningToEliminateLeaven
open Catalog

def words : List String := ["משנה:", "הַהוֹלֵךְ", "לִשְׁחוֹט", "אֶת", "פִּסְחוֹ", "וְלָמוּל", "אֶת", "בְּנוֹ", "וְלֶאֱכוֹל", "סְעוּדַת", "אֵירוּסִין", "בְּבֵית", "חָמִיו", "וְנִזְכַּר", "שֶׁיֶּשׁ", "לוֹ", "חָמֵץ", "בְּתוֹךְ", "בֵּיתוֹ", "אִם", "יָכוֹל", "לַחֲזוֹר", "וּלְבַעֵר", "וְלַחֲזוֹר", "לְמִצְוָתוֹ", "יַחֲזוֹר.", "וְאִם", "לֹא", "יְבַטֵּל", "בְלִיבּוֹ.", "לְהַצִּיל", "מִיַּד", "הַגַּיִיס", "וּמִיַּד", "הַנָּהָר", "וּמִן", "הַדְּלֵיקָה", "וּמִן", "הַמַּפּוֹלֶת", "יְבַטֵּל", "בְּלִיבּוֹ.", "וְלִשְׁבּוֹת", "שְׁבִיתַת", "הָרְשׁוּת", "יַחֲזוֹר", "מִיָּד:"]

abbrev back2108 (rescue duty time : Bool) := !rescue && (!duty || time)

theorem textualCase (r d : Bool) :
    ((words.drop 19).take 11 = ["אִם", "יָכוֹל", "לַחֲזוֹר", "וּלְבַעֵר", "וְלַחֲזוֹר", "לְמִצְוָתוֹ", "יַחֲזוֹר.", "וְאִם", "לֹא", "יְבַטֵּל", "בְלִיבּוֹ."]) ∧
    (back2108 r d true ≠ back2108 r d false ↔ r = false ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases d <;> decide

theorem consequence (r d : Bool) :
    ((words.drop 30).take 16 = ["לְהַצִּיל", "מִיַּד", "הַגַּיִיס", "וּמִיַּד", "הַנָּהָר", "וּמִן", "הַדְּלֵיקָה", "וּמִן", "הַמַּפּוֹלֶת", "יְבַטֵּל", "בְּלִיבּוֹ.", "וְלִשְׁבּוֹת", "שְׁבִיתַת", "הָרְשׁוּת", "יַחֲזוֹר", "מִיָּד:"]) ∧
    ((∀ t, back2108 r d t = back2108 r d true) ↔ r = true ∨ d = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases d <;> decide

end Talmud.ReturningToEliminateLeaven
