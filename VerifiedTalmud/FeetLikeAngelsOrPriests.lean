import VerifiedTalmud.Catalog
/-! 1:1:18–19. Rabbi Levi and Rabbi Simon; one says like angels and one like priests, without saying who holds which. Rabbi Shmuel bar Sotar, quoted by Rabbi Ḥanina bar Andrei, has no catalog entry. Three verses answer the three blessings in the morning and three more in the additional service. -/
namespace Talmud.FeetLikeAngelsOrPriests
open Catalog

def paragraph18 : List String := ["זֶהוּ", "שֶׁעוֹמֵד", "וּמִתְפַּלֵּל", "צָרִיךְ", "לְהַשְׁווֹת", "אֶת", "רַגְלָיו.", "תְּרֵין", "אֲמוֹרַיִּן", "רִבִּי", "לֵוִי", "וְרִבִּי", "סִימוֹן", "חַד", "אָמַר", "כְּמַלְאָכִים", "וְחַד", "אָמַר", "כְּכֹהֲנִים.", "מַאן", "דְּאָמַר", "כְּכֹהֲנִים", "לֹא", "תַעֲלֶה", "בְמַעֲלוֹת", "עַל", "מִזְבְּחִי.", "שֶׁהָיוּ", "מְהַלְּכִים", "עֵקֶב", "בְּצַד", "גּוּדָל", "וְגּוּדָל", "אֵצֶל", "עֵקֶב.", "וּמַאן", "דְּאָמַר", "כְּמַלְאָכִים", "וְרַגְלֵיהֶם", "רֶגֶל", "יְשָׁרָה.", "רִבִּי", "חֲנִינָא", "בַר", "אַנְדְּרֵיי", "בְּשֵׁם", "רִבִּי", "שְׁמוּאֵל", "בַּר", "סוֹטָר", "הַמַּלְאָכִים", "אֵין", "לָהֵן", "קְפִיצִין", "וּמַה", "טַעֲמָא", "קִרְבֵת", "עַל", "חַד", "מִן", "קָמַיָיא", "קַיָימַּיָּא."]
def paragraph19 : List String := ["אָמַר", "רִבִּי", "הוּנָא", "זֶה", "שֶׁרוֹאֶה", "אֶת", "הַכֹּהֲנִים", "בְּבֵית", "הַכְּנֶסֶת", "בִּבְרָכָה", "רִאשׁוֹנָה", "צָרִיךְ", "לוֹמַר", "בָּרְכוּ", "אֶת", "יי", "מַלְאָכָיו.", "בִּשְׁנִיָּיה", "בָּרְכוּ", "אֶת", "יי", "כָּל", "צְבָאָיו.", "בִּשְׁלִישִׁית", "בָּרְכוּ", "אֶת", "יי", "כָּל", "מַעֲשָׂיו.", "בְּמוּסַף", "בִּבְרָכָה", "הָרִאשׁוֹנָה", "צָרִיךְ", "לוֹמַר", "שִׁיר", "הַמַּעֲלוֹת", "הִנֵּה", "בָּרְכוּ", "אֶת", "יי", "כָּל", "עַבְדֵי", "יי", "הָעוֹמְדִים", "בְּבֵית", "יי", "בַּלֵּילוֹת.", "בִּשְׁנִיָּיה", "שְׂאוּ", "יְדֵיכֶם", "קֹדֶשׁ.", "בִּשְׁלִישִׁית", "יְבָרֶכְךָ", "יי", "מִצִּיּוֹן.", "אִם", "הָיוּ", "אַרְבַּע", "חוֹזֵר", "תְּלִיתִיאָתָא", "בְקַדְמִיתָא", "וּרְבִיְעָתָא", "בִתְנִיְוואָתָא."]

def words : List String := paragraph18 ++ paragraph19


def inPassage (p : Person) : Bool :=
  if p = «rabbi-levi» then decide ((words.drop 9).take 2 = ["רִבִּי", "לֵוִי"]) else
  if p = «rabbi-simon» then decide ((words.drop 11).take 2 = ["וְרִבִּי", "סִימוֹן"]) else
  if p = «rebbi-hinena-b-andreas» then decide ((words.drop 42).take 3 = ["חֲנִינָא", "בַר", "אַנְדְּרֵיי"]) else
  if p = «rebbi-huna» then decide ((words.drop 62).take 3 = ["אָמַר", "רִבִּי", "הוּנָא"]) else
  false

theorem textualCase (l s : Nat) :
    (inPassage «rabbi-levi» = true ∧
     inPassage «rabbi-simon» = true ∧
     inPassage «rebbi-hinena-b-andreas» = true ∧
     inPassage «rebbi-huna» = true ∧
     (words.drop 7).take 2 = ["תְּרֵין", "אֲמוֹרַיִּן"]) ∧
    (l = 1 → s = 1 → l + s = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (m a : Nat) :
    (inPassage «rabbi-levi» = true ∧
     inPassage «rabbi-simon» = true ∧
     inPassage «rebbi-hinena-b-andreas» = true ∧
     inPassage «rebbi-huna» = true ∧
     (words.drop 91).take 3 = ["בְּמוּסַף", "בִּבְרָכָה", "הָרִאשׁוֹנָה"]) ∧
    (m = 3 → a = 3 → m + a = 6) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FeetLikeAngelsOrPriests
