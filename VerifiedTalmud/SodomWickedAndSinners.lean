import VerifiedTalmud.Catalog
/-! 10:3:4. No share. This world. -/
namespace Talmud.SodomWickedAndSinners
open Catalog

def words : List String := ["אַנְשֵׁי", "סְדוֹם", "אֵין", "לָהֶם", "חֵלֶק", "לָעוֹלָם", "הַבָּא", "וְאֵינָן", "רוֹאִין", "לְעָתִיד", "לָבוֹא.", "מַאי", "טַעֲמָא.", "וְאַנְשֵׁי", "סְדוֹם", "רָעִים", "וְחַטָּאִים", "לַיי", "מְאֹד.", "רָעִים", "וְחַטָּאִים", "בָּעוֹלָם", "הַזֶּה.", "לַיי", "מְאֹד", "לְעָתִיד", "לָבוֹא.", "דָּבָר", "אַחֵר.", "רָעִים", "אֵילּוּ", "לָאֵילּוּ.", "וְחַטָּאִים", "בְּגִילּוּי", "עֲרָיוֹת.", "לַיי", "בַּעֲבוֹדָה", "זָרָה.", "מְאֹד", "בִּשְׁפִיכוּת", "דָּמִים."]

abbrev share4563 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 7 = ["אַנְשֵׁי", "סְדוֹם", "אֵין", "לָהֶם", "חֵלֶק", "לָעוֹלָם", "הַבָּא"]) ∧
    (share4563 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 4 = ["רָעִים", "וְחַטָּאִים", "בָּעוֹלָם", "הַזֶּה."]) ∧
    (share4563 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SodomWickedAndSinners
