import VerifiedTalmud.Catalog
/-! 5:6:1. Assume an untrue denial affirmed by Amen. The second oath concerns only the additional sale or slaughter claim. Classify the examples by the concluding principle. The last injury claim concerns a slave’s tooth and eye. -/
namespace Talmud.SixDenialsUnderOath
open Catalog

def words : List String := ["משנה:", "גָּנַבְתָּ", "אֶת", "שׁוֹרִי", "וְהוּא", "אוֹמֵר", "לֹא", "גָנַבְתִּי", "מַשְׁבִּיעֲךָ", "אָנִי", "וְאָמַר", "אָמֵן", "חַיָיב.", "גָּנַבְתִּי", "אֲבָל", "לֹא", "טָבַחְתִּי", "וְלֹא", "מָכַרְתִּי", "מַשְׁבִּיעֲךָ", "אָנִי", "וְאָמַר", "אָמֵן", "פָּטוּר.", "הֵמִית", "שׁוֹרְךָ", "אֶת", "שׁוֹרִי", "וְהוּא", "אוֹמֵר", "לֹא", "הֵמִית", "מַשְׁבִּיעֲךָ", "אָנִי", "וְאָמַר", "אָמֵן", "חַיָיב.", "הֵמִית", "שׁוֹרְךָ", "אֶת", "עַבְדִּי", "וְהוּא", "אוֹמֵר", "לֹא", "הֵמִית", "מַשְׁבִּיעֲךָ", "אָנִי", "וְאָמַר", "אָמֵן", "פָּטוּר.", "אָמַר", "לוֹ", "חָבַלְתָּ", "בִּי", "וְעָשִׂיתָ", "בִּי", "חַבּוּרָה", "וְהוּא", "אוֹמֵר", "לֹא", "חָבַלְתִּי", "וְלֹא", "עָשִׂיתִי", "בְךָ", "חַבּוּרָה", "מַשְׁבִּיעֲךָ", "אָנִי", "וְאָמַר", "אָמֵן", "חַיָיב.", "אָמַר", "לֹו", "עַבְדּוֹ", "הִפַּלְתָּ", "אֶת", "שִׁנִּי", "וְסִימִּיתָ", "אֶת", "עֵינִי", "וְהוּא", "אוֹמֵר", "לֹא", "הִפַּלְתִּי", "וְלֹא", "סִימִּיתִי", "מַשְׁבִּיעֲךָ", "אָנִי", "וְאָמַר", "אָמֵן", "פָּטוּר.", "זֶה", "הַכְּלָל", "כָּל", "הַמְשַׁלֵּם", "עַל", "פִּי", "עַצְמוֹ", "חַיָיב.", "וְשֶׁאֵינוֹ", "מְשַׁלֵּם", "עַל", "פִּי", "עַצְמוֹ", "פָּטוּר:"]

inductive Claim1206 where
  | theft | saleOrSlaughter | ox | slave | injury | toothAndEye
  deriving DecidableEq
open Claim1206
abbrev onAdmission1206 : Claim1206 → Bool
  | theft | ox | injury => true
  | _ => false
abbrev denials1206 := [theft,saleOrSlaughter,ox,slave,injury,toothAndEye]

theorem textualCase  :
    ((words.drop 1).take 12 = ["גָּנַבְתָּ", "אֶת", "שׁוֹרִי", "וְהוּא", "אוֹמֵר", "לֹא", "גָנַבְתִּי", "מַשְׁבִּיעֲךָ", "אָנִי", "וְאָמַר", "אָמֵן", "חַיָיב."] ∧
     (words.drop 13).take 11 = ["גָּנַבְתִּי", "אֲבָל", "לֹא", "טָבַחְתִּי", "וְלֹא", "מָכַרְתִּי", "מַשְׁבִּיעֲךָ", "אָנִי", "וְאָמַר", "אָמֵן", "פָּטוּר."]) ∧
    (onAdmission1206 theft = true ∧ onAdmission1206 saleOrSlaughter = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 90).take 14 = ["זֶה", "הַכְּלָל", "כָּל", "הַמְשַׁלֵּם", "עַל", "פִּי", "עַצְמוֹ", "חַיָיב.", "וְשֶׁאֵינוֹ", "מְשַׁלֵּם", "עַל", "פִּי", "עַצְמוֹ", "פָּטוּר:"]) ∧
    (denials1206.filter onAdmission1206 = [theft,ox,injury] ∧ denials1206.filter (fun c => !onAdmission1206 c) = [saleOrSlaughter,slave,toothAndEye]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SixDenialsUnderOath
