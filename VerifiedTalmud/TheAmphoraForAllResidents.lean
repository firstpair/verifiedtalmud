import VerifiedTalmud.Catalog
/-! 7:6:1. Given the declaration for all residents, compare the listed adult children and Hebrew servants with the wife. The text includes both sexes in the paired categories. Apply the stated lack of an independent hand to the minor children and the Canaanite servants in the mishna’s classification. The second coordinate does not change either test. -/
namespace Talmud.TheAmphoraForAllResidents
open Catalog

def words : List String := ["משנה:", "כֵּיצַד", "מִשְׁתַּתְּפִין", "בַּמָּבוֹי", "מַנִּיחַ", "אֶת", "הֶחָבִית", "וְאוֹמֵר", "הֲרֵי", "זוֹ", "לְכָל", "בְּנֵי", "הַמָּבוֹי", "וּמְזַכֶּה", "לָהֶן", "עַל", "יְדֵי", "בְנוֹ", "וּבִתּוֹ", "הַגְּדוֹלִים", "וְעַל", "יְדֵי", "עַבְדּוֹ", "וְשִׁפְחָתוֹ", "הָעִבְרִים", "וְעַל", "יְדֵי", "אִשְׁתּוֹ.", "אֲבָל", "אֵינוֹ", "מְזַכֶּה", "לֹא", "עַל", "יְדֵי", "בְנוֹ", "וּבִתּוֹ", "הַקְּטַנִּים", "וְלֹא", "עַל", "יְדֵי", "עַבְדוֹ", "וְשִׁפְחָתוֹ", "הַכְּנַעֲנִים", "מִפְּנֵי", "שֶׁיָדָן", "כְּיָדוֹ:"]

inductive Agent1050 where
  | child (adult daughter : Bool)
  | servant (hebrew female : Bool)
  | wife
  deriving DecidableEq
open Agent1050
def transfer1050 : Agent1050 → Bool
  | child adult _ => adult
  | servant hebrew _ => hebrew
  | wife => true

theorem textualCase (d f : Bool) :
    ((words.drop 15).take 5 = ["עַל", "יְדֵי", "בְנוֹ", "וּבִתּוֹ", "הַגְּדוֹלִים"] ∧
     (words.drop 20).take 5 = ["וְעַל", "יְדֵי", "עַבְדּוֹ", "וְשִׁפְחָתוֹ", "הָעִבְרִים"] ∧
     (words.drop 25).take 3 = ["וְעַל", "יְדֵי", "אִשְׁתּוֹ."]) ∧
    (transfer1050 (child true d) = transfer1050 wife ∧ transfer1050 (servant true f) = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases f <;> decide

theorem consequence (a d h f : Bool) :
    ((words.drop 31).take 15 = ["לֹא", "עַל", "יְדֵי", "בְנוֹ", "וּבִתּוֹ", "הַקְּטַנִּים", "וְלֹא", "עַל", "יְדֵי", "עַבְדוֹ", "וְשִׁפְחָתוֹ", "הַכְּנַעֲנִים", "מִפְּנֵי", "שֶׁיָדָן", "כְּיָדוֹ:"]) ∧
    ((transfer1050 (child a d) = false ↔ a = false) ∧ (transfer1050 (servant h f) = false ↔ h = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases d <;> cases h <;> cases f <;> decide

end Talmud.TheAmphoraForAllResidents
