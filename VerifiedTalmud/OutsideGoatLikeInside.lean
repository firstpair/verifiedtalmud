import VerifiedTalmud.Catalog
/-! 1:3:1. The flag says whether it was known at the end. Yes. -/
namespace Talmud.OutsideGoatLikeInside
open Catalog

def words : List String := ["משנה:", "אֵין", "בָּהּ", "יְדִיעָה", "בַתְּחִילָּה", "אֲבָל", "יֵשׁ", "בָּהּ", "יְדִיעָה", "בַסּוֹף", "שָׂעִיר", "הַנַּעֲשֶׂה", "בַחוּץ", "וְיוֹם", "הַכִּיפּוּרִים", "מְכַפֵּר", "שֶׁנֶּאֱמַר", "מִלְּבַד", "חַטַּאת", "הַכִּיפּוּרִים", "עַל", "מַה", "שֶּׁזֶּה", "מְכַפֵּר", "זֶה", "מְכַפֵּר.", "מָה", "הַפְּנִימִי", "אֵין", "מְכַפֵּר", "אֶלָּא", "עַל", "דָּבָר", "שֶׁיֵּשׁ", "בּוֹ", "יְדִיעָה", "אַף", "חִיצוֹן", "לֹא", "יְכַפֵּר", "אֶלָּא", "עַל", "דָּבָר", "שֶׁיֵּשׁ", "בּוֹ", "יְדִיעָה:"]

abbrev atones3146 (knownAtEnd : Bool) : Bool := knownAtEnd

theorem textualCase  :
    ((words.drop 1).take 15 = ["אֵין", "בָּהּ", "יְדִיעָה", "בַתְּחִילָּה", "אֲבָל", "יֵשׁ", "בָּהּ", "יְדִיעָה", "בַסּוֹף", "שָׂעִיר", "הַנַּעֲשֶׂה", "בַחוּץ", "וְיוֹם", "הַכִּיפּוּרִים", "מְכַפֵּר"]) ∧
    (atones3146 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 36).take 10 = ["אַף", "חִיצוֹן", "לֹא", "יְכַפֵּר", "אֶלָּא", "עַל", "דָּבָר", "שֶׁיֵּשׁ", "בּוֹ", "יְדִיעָה:"]) ∧
    (atones3146 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OutsideGoatLikeInside
