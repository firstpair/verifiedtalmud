import VerifiedTalmud.Catalog
/-! 8:3:1. Eating and drinking share one category. Work adds another even when both forms of consumption occur. Use qualifying acts as inputs. Inedible food and the listed excluded drinks contribute nothing to this count. -/
namespace Talmud.OneLapseAndTwoKindsOfLiability
open Catalog

def words : List String := ["משנה:", "אָכַל", "וְשָׁתָה", "בְּהֶעְלֵם", "אֶחָד", "אֵינוֹ", "חַיָיב", "אֶלָּא", "חַטָּאת", "אַחַת.", "אָכַל", "וְשָׁתָה", "וְעָשָׂה", "מְלָאכָה", "חַיָיב", "שְׁתֵּי", "חַטָּאוֹת.", "אָכַל", "אוֹכְלִין", "שֶׁאֵינָן", "רְאוּיִין", "לַאֲכִילָה", "וְשָׁתָה", "מַשְׁקִין", "שֶׁאֵינָן", "רְאוּיִין", "לִשְׁתִיָּה", "שָׁתָה", "צִיר", "אוֹ", "מוּרְיֵיס", "פָּטוּר:", "תִּינוֹקוֹת", "אֵין", "מְעַנִּין", "אוֹתָן", "בְּיוֹם", "הַכִּפּוּרִים", "אֲבָל", "מְחַנְּכִין", "אוֹתָם", "קוֹדֶם", "שָׁנָה", "וְקוֹדֶם", "שְׁתַּיִם", "בִּשְׁבִיל", "שֶׁיִּהוּ", "רְגִילִין", "לַמִּצְוֹת:"]

abbrev count450 (eat drink work : Bool) := (eat || drink).toNat + work.toNat

theorem textualCase  :
    ((words.drop 1).take 9 = ["אָכַל", "וְשָׁתָה", "בְּהֶעְלֵם", "אֶחָד", "אֵינוֹ", "חַיָיב", "אֶלָּא", "חַטָּאת", "אַחַת."] ∧
     (words.drop 10).take 7 = ["אָכַל", "וְשָׁתָה", "וְעָשָׂה", "מְלָאכָה", "חַיָיב", "שְׁתֵּי", "חַטָּאוֹת."]) ∧
    (count450 true true false = 1 ∧ count450 true true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    ((words.drop 17).take 10 = ["אָכַל", "אוֹכְלִין", "שֶׁאֵינָן", "רְאוּיִין", "לַאֲכִילָה", "וְשָׁתָה", "מַשְׁקִין", "שֶׁאֵינָן", "רְאוּיִין", "לִשְׁתִיָּה"] ∧
     (words.drop 27).take 5 = ["שָׁתָה", "צִיר", "אוֹ", "מוּרְיֵיס", "פָּטוּר:"]) ∧
    (count450 false false w = w.toNat) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.OneLapseAndTwoKindsOfLiability
