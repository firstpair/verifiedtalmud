import VerifiedTalmud.Catalog
/-! 4:12:1. Yes. Ḥaliṣah with the blemished, levirate with the acceptable. -/
namespace Talmud.OldestMaySwallowAll
open Catalog

def words : List String := ["משנה:", "אַרְבָּעָה", "אַחִין", "נְשׂוּאִין", "לְאַרְבַּע", "נָשִׁים", "וָמֵתוּ", "אִם", "רָצָה", "הַגָּדוֹל", "שֶׁבָּהֶם", "לְיַיבֶּם", "אֶת", "כּוּלָּן", "הָרְשׁוּת", "בְּיָדוֹ.", "מִי", "שֶּׁהָיָה", "נָשׂוּי", "לִשְׁתֵּי", "נָשִׁים", "וָמֵת", "בִּיאָתָהּ", "אוֹ", "חֲלִיצָתָהּ", "שֶׁל", "אַחַת", "מֵהֶן", "פּוֹטֶרֶת", "צָרָתָהּ.", "הָיְתָה", "אַחַת", "כְּשֵׁירָה", "וְאַחַת", "פְּסוּלָה", "אִם", "הָיָה", "חוֹלֵץ", "חוֹלֵץ", "לַפְּסוּלָה", "וְאִם", "הָיָה", "מְיַיבֵּם", "מְיַיבֵּם", "לַכְּשֵׁירָה."]

abbrev withWhom3150 (halitza : Bool) : String := if halitza then "blemished" else "acceptable"

theorem textualCase  :
    ((words.drop 7).take 9 = ["אִם", "רָצָה", "הַגָּדוֹל", "שֶׁבָּהֶם", "לְיַיבֶּם", "אֶת", "כּוּלָּן", "הָרְשׁוּת", "בְּיָדוֹ."]) ∧
    (withWhom3150 false = "acceptable") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 35).take 10 = ["אִם", "הָיָה", "חוֹלֵץ", "חוֹלֵץ", "לַפְּסוּלָה", "וְאִם", "הָיָה", "מְיַיבֵּם", "מְיַיבֵּם", "לַכְּשֵׁירָה."]) ∧
    (withWhom3150 true = "blemished") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OldestMaySwallowAll
