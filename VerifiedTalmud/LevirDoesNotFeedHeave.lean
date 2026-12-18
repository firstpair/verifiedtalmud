import VerifiedTalmud.Catalog
/-! 5:4:1. Count the days before the levir. Not if any day falls to the levir. -/
namespace Talmud.LevirDoesNotFeedHeave
open Catalog

def words : List String := ["משנה:", "הַיָּבָם", "אֵינוֹ", "מַאֲכִיל", "בַּתְּרוּמָה.", "עָשְׂתָה", "שִׁשָּׁה", "חֳדָשִׁים", "בִּפְנֵי", "הַבַּעַל", "וְשִׁשָּׁה", "חֳדָשִׁים", "בִּפְנֵי", "הַיָּבָם", "וַאֲפִילוּ", "כוּלָּן", "בִּפְנֵי", "הַבַּעַל", "חָסֵר", "יוֹם", "אֶחָד", "בִּפְנֵי", "הַיָּבָם", "אוֹ", "כוּלָּן", "בִּפְנֵי", "הַיָּבָם", "חָסֵר", "יוֹם", "אֶחָד", "בִּפְנֵי", "הַבַּעַל", "אֵינָהּ", "אוֹכֶלֶת", "בַּתְּרוּמָה.", "זוֹ", "מִשְׁנָה", "רִאשׁוֹנָה.", "בֵּית", "דִּין", "שֶׁלְּאַחֲרֵיהֶן", "אָמְרוּ", "אֵין", "הָאִשָּׁה", "אוֹכֶלֶת", "בַּתְּרוּמָה", "עַד", "שֶׁתִּיכָּנֵס", "לַחוּפָּה."]

abbrev eats2813 (levirDays : Nat) : Bool := levirDays == 0

theorem textualCase  :
    ((words.drop 1).take 4 = ["הַיָּבָם", "אֵינוֹ", "מַאֲכִיל", "בַּתְּרוּמָה."]) ∧
    (eats2813 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 12 = ["אוֹ", "כוּלָּן", "בִּפְנֵי", "הַיָּבָם", "חָסֵר", "יוֹם", "אֶחָד", "בִּפְנֵי", "הַבַּעַל", "אֵינָהּ", "אוֹכֶלֶת", "בַּתְּרוּמָה."]) ∧
    (eats2813 1 = false ∧ eats2813 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LevirDoesNotFeedHeave
