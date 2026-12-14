import VerifiedTalmud.Catalog
/-! 1:1:18. Take ten handbreadths of height and four of width, the measures stated for the object in the public domain. Compare the stated height and width of the two cases. -/
namespace Talmud.TenHighFourWide
open Catalog

def words : List String := ["רִבִּי", "חִסְדָּא", "בְשֵׁם", "אַשִּׁי.", "קָנֶה", "נָעוּץ", "בִּרְשׁוּת", "הָרַבִּים", "גָּבוֹהַּ", "עֲשָׂרָה", "טְפָחִים.", "הַמִּשְׁתַּמֵּשׁ", "מִתּוֹכוֹ", "לִרְשׁוּת", "הָרַבִּים", "וּמֵרְשׁוּת", "הָרַבִּים", "לְתוֹכוֹ", "חַיָיב.", "רַב", "אָמַר.", "תַּרְכּוֹס", "שֶׁהוּא", "עוֹמֵד", "בִּרְשׁוּת", "הָרַבִּים", "גָּבוֹהַּ", "עֲשָׂרָה", "טְפָחִים", "וְרוֹחַב", "ד׳.", "הַמִּשְׁתַּמֵּשׁ", "מִתּוֹכוֹ", "לִרְשׁוּת", "הָרַבִּים", "וּמֵרְשׁוּת", "הָרַבִּים", "לְתוֹכוֹ", "חַיָיב.", "תַּנֵּי", "רִבִּי", "הוֹשַׁעְיָה.", "מְנוֹרָה", "שֶׁהִיא", "עוֹמֶדֶת", "בִּרְשׁוּת", "הָרַבִּים", "גָּובְהָהּ", "עֲשָׂרָה", "וּפִירְחָהּ", "אַרְבָּעָה.", "הַמִּשְׁתַּמֵּשׁ", "מִתּוֹכָהּ", "לִרְשׁוּת", "הָרַבִּים", "וּמֵרְשׁוּת", "הָרַבִּים", "לְתוֹכָהּ", "חַיָיב.", "אָמַר", "רִבִּי", "מָנָא.", "לֹא", "סוֹף", "דָּבָר", "מְנוֹרָה.", "אֶלָּא", "אֲפִילוּ", "קָנֶה", "בִּרְשׁוּת", "הָרַבִּים", "גָּבוֹהַּ", "עֲשָׂרָה", "טְפָחִים", "וְטַבֻּלָה", "נְתוּנָה", "בְרֹאשׁוֹ.", "הַמִּשְׁתַּמֵּשׁ", "מִתּוֹכוֹ", "לִרְשׁוּת", "הָרַבִּים", "וּמֵרְשׁוּת", "הָרַבִּים", "לְתוֹכוֹ", "חַיָיב."]

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 19).take 2 = ["רַב", "אָמַר."]) else
  if p = «rabbi-oshaya» then decide ((words.drop 39).take 3 = ["תַּנֵּי", "רִבִּי", "הוֹשַׁעְיָה."]) else
  false

theorem textualCase (h w : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 26).take 4 = ["גָּבוֹהַּ", "עֲשָׂרָה", "טְפָחִים", "וְרוֹחַב"]) ∧
    (h = 10 → w = 4 → w < h ∧ h - w = 6) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (h w a b : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 47).take 4 = ["גָּובְהָהּ", "עֲשָׂרָה", "וּפִירְחָהּ", "אַרְבָּעָה."]) ∧
    (h = 10 → w = 4 → a = 10 → b = 4 → h = a ∧ w = b) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TenHighFourWide
