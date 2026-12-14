import VerifiedTalmud.Catalog
/-! 4:1:14–15. Count one offering for the morning and the rest of the two for the afternoon, following the reading that divides the day. The teaching places each slaughter at the second ring, at opposite corners. Only the ring number is compared. -/
namespace Talmud.TwoDailyLambs
open Catalog

def paragraph14 : List String := ["מַה", "טַעֲמוֹן", "דְּרַבָּנָן.", "שְׁנַיִם", "לַיּוֹם.", "חֲלוֹק", "אֶת", "הַיּוֹם.", "טַעְמָא", "דְּרִבִּי", "יוּדָה", "שְׁנַיִם", "לַיּוֹם", "חוֹבָה", "לַיּוֹם.", "שְׁנַיִם", "לַיּוֹם", "שְׁנֵי", "פָּרַקְלֵיטִין", "לַיּוֹם.", "שְׁנַיִם", "לַיּוֹם.", "שֶׁתְּהֵא", "שְׁחִיטָתָן", "לְשֵׁם", "הַיּוֹם."]
def paragraph15 : List String := ["שְׁנַיִם", "לַיּוֹם.", "שֶּׁתְּהֵא", "שְׁחִיטָתָן", "כְּנֶגֶד", "הַיּוֹם.", "הֲדָא", "הִיא", "דְּתַנִּינָן", "תַּמָּן", "תָּמִיד", "שֶׁל", "שַׁחַר", "הָיָה", "נִשְׁחָט", "עַל", "קֶרֶן", "מַעֲרָבִית", "צְפוֹנִית", "עַל", "טַבַּעַת", "שְׁנִיָּיה", "כְּנֶגֶד", "הַיּוֹם", "וְשֶׁל", "בֵּין", "הָעַרְבַּיִם", "הָיָה", "נִשְׁחָט", "עַל", "קֶרֶן", "צְפוֹנִית", "מִזְרָחִית", "עַל", "טַבַּעַת", "שְׁנִיָּיה", "כְּנֶגֶד", "הַיּוֹם.", "וְהוּא", "שֶׁיְּהֵא", "יוֹדֵעַ", "אֵי", "זֶה", "מֵהֶן", "נִשְׁחַט", "בְּשַׁחֲרִית", "וְאֵי", "זֶה", "מֵהֶן", "נִשְׁחַט", "בָּעֲרָבִית."]

def words : List String := paragraph14 ++ paragraph15


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 10).take 1 = ["יוּדָה"]) else
  false

theorem textualCase (m e : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 5 = ["שְׁנַיִם", "לַיּוֹם.", "חֲלוֹק", "אֶת", "הַיּוֹם."]) ∧
    (m + e = 2 → m = 1 → e = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (r s : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 36).take 9 = ["תָּמִיד", "שֶׁל", "שַׁחַר", "הָיָה", "נִשְׁחָט", "עַל", "קֶרֶן", "מַעֲרָבִית", "צְפוֹנִית"]) ∧
    (r = 2 → s = 2 → r = s) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TwoDailyLambs
