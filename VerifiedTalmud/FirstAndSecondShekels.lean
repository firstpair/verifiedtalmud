import VerifiedTalmud.Catalog
/-! 2:1:6. A true flag marks the first shekels. The second ones go to the old fund. One is by the order of sending and one by the order of arrival with the treasurers. The text does not say which of the two sages held which. -/
namespace Talmud.FirstAndSecondShekels
open Catalog

def words : List String := ["תַּנֵּי", "הָרִאשׁוֹנִים", "נוֹפְלִין", "לְתְקְלִין", "חַדְּתִין", "וְהַשְּׁנִיִים", "נוֹפְלִים", "לְתִקְלִין", "עֲתִיקִין.", "אֵילּוּ", "הֵן", "הָרִאשׁוֹנִים", "וְאֵילּוּ", "הֵן", "הַשְּׁנִיִים.", "רִבִּי", "פִּינְחָס", "בֵּירִבִּי", "חֲנַנְיָה", "וְרִבִּי", "אַבָּא", "מָרִי.", "חַד", "אָמַר.", "אֵילּוּ", "שֶׁשִּׁילְחוּ", "בְנֵי", "הָעִיר", "תְּחִילָּה.", "וְחוֹרָנָה", "אָמַר.", "אֵילּוּ", "שֶׁהִגִּיעוּ", "לִידֵי", "גִיזְבָּרִין", "תְּחִילָּה."]

abbrev newFund (first : Bool) := first

def inPassage (p : Person) : Bool :=
  if p = «rebbi-phineas-b-rebbi-hanina» then decide ((words.drop 16).take 3 = ["פִּינְחָס", "בֵּירִבִּי", "חֲנַנְיָה"]) else
  if p = «rebbi-abba-mari» then decide ((words.drop 20).take 2 = ["אַבָּא", "מָרִי."]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rebbi-phineas-b-rebbi-hanina» = true ∧
     inPassage «rebbi-abba-mari» = true ∧
     (words.drop 1).take 8 = ["הָרִאשׁוֹנִים", "נוֹפְלִין", "לְתְקְלִין", "חַדְּתִין", "וְהַשְּׁנִיִים", "נוֹפְלִים", "לְתִקְלִין", "עֲתִיקִין."]) ∧
    (newFund f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rebbi-phineas-b-rebbi-hanina» = true ∧
     inPassage «rebbi-abba-mari» = true ∧
     (words.drop 24).take 5 = ["אֵילּוּ", "שֶׁשִּׁילְחוּ", "בְנֵי", "הָעִיר", "תְּחִילָּה."] ∧
     (words.drop 31).take 5 = ["אֵילּוּ", "שֶׁהִגִּיעוּ", "לִידֵי", "גִיזְבָּרִין", "תְּחִילָּה."]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FirstAndSecondShekels
