import VerifiedTalmud.Catalog
/-! 5:2:1. The number is the role: 0 for overseers, 1 for treasurers, 2 for any office spending public money. There are no fewer than seven overseers and three treasurers. Ben Aḥiyyah and Eleazar of the curtains, the two exceptions the mishna names, have no catalog entry. The roles are as before. No fewer than two hold any office over public money. -/
namespace Talmud.SevenOverseersAndThreeTreasurers
open Catalog

def words : List String := ["משנה:", "אֵין", "פּוֹחֲתִין", "מִשִּׁבְעָה", "מַרְכּוֹלִין", "וּשְׁלשָׁה", "גִּיזְבָּרִין.", "וְאֵין", "עוֹשִׂין", "שְׂרָרָה", "עַל", "הַצִּבּוּר", "בְּמָמוֹן", "פָּחוּת", "מִשְּׁנַיִם.", "חוּץ", "מִבֶּן", "אֲחִיָּה", "שֶׁעַל", "חוֹלֵי", "מֵעַיִם", "וְאֶלְעָזָר", "שֶׁעַל", "הַפָּרוֹכוֹת", "שֶׁאוֹתָן", "קִיבְּלוּ", "הַצִּיבּוּר", "עֲלֵיהֶן:"]

abbrev minimumOfficers (role : Nat) : Nat := if role = 0 then 7 else if role = 1 then 3 else 2

theorem textualCase  :
    ((words.drop 1).take 5 = ["אֵין", "פּוֹחֲתִין", "מִשִּׁבְעָה", "מַרְכּוֹלִין", "וּשְׁלשָׁה"]) ∧
    (minimumOfficers 0 = 7 ∧ minimumOfficers 1 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 7 = ["וְאֵין", "עוֹשִׂין", "שְׂרָרָה", "עַל", "הַצִּבּוּר", "בְּמָמוֹן", "פָּחוּת"]) ∧
    (minimumOfficers 2 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SevenOverseersAndThreeTreasurers
