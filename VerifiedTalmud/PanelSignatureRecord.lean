import VerifiedTalmud.Catalog
/-! 5:5:5. Assume a three-member original panel and that every surviving judge signs once. Allow at most one absent signatory and no extra signatures. The written statement identifies which size actually deliberated. -/
namespace Talmud.PanelSignatureRecord
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוֹסֵי.", "וְתִשְׁמַע", "מִינָהּ.", "שְׁלֹשָׁה", "שֶׁדָּנוּ", "וּמֵת", "אֶחָד", "מֵהֶן.", "חוֹתְמִין", "בִּשְׁנַיִם", "וְכוֹתְבִין.", "אַף", "עַל", "פִּי", "שֶׁחָתַמְנוּ", "בִשְׁנַיִם", "בִּשְׁלֹשָׁה", "דָנַנּוּ.", "אָמַר", "רִבִּי", "חַגַּיי.", "מַתְנִיתָא", "אָמְרָה", "כֵן.", "הַדַּיָינִין", "חוֹתְמִין", "בּוֹ", "מִלְּמַטָּה", "אוֹ", "הָעֵדִים.", "וּלְמֵידִין", "מִידַּת", "הַדִּין", "מִפְּרוֹזְבּוֹל.", "אַשְׁכַּח", "תַּנֵּי.", "הוּא", "לָמַד", "מִידַּת", "הַדִּין", "מִפְּרוֹזְבּוֹל."]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-haggai» then decide ((words.drop 22).take 1 = ["חַגַּיי."]) else
  false

theorem textualCase (signed : Nat) :
    (inPassage «rabbi-haggai» = true ∧
     (words.drop 5).take 5 = ["שְׁלֹשָׁה", "שֶׁדָּנוּ", "וּמֵת", "אֶחָד", "מֵהֶן."] ∧
     (words.drop 10).take 3 = ["חוֹתְמִין", "בִּשְׁנַיִם", "וְכוֹתְבִין."]) ∧
    (signed + 1 = 3 → signed = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (size absent : Nat) :
    (inPassage «rabbi-haggai» = true ∧
     (words.drop 13).take 7 = ["אַף", "עַל", "פִּי", "שֶׁחָתַמְנוּ", "בִשְׁנַיִם", "בִּשְׁלֹשָׁה", "דָנַנּוּ."]) ∧
    (absent ≤ 1 → size = 2 + absent → (size = 2 ∨ size = 3) ∧ (size = 3 ↔ absent = 1)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.PanelSignatureRecord
