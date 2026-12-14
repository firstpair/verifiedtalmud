import VerifiedTalmud.Catalog
/-! 1:2:1–2. The number counts days before the festival; the flag marks a sukkah made for the festival. A handbreadth is four fingerbreadths; the flag selects Rebbi Yose’s view that any amount suffices. Rebbi Yose here is the amora, who has no entry in the catalog. -/
namespace Talmud.RenewingAnOldSukkah
open Catalog

def paragraph1 : List String := ["משנה:", "סוּכָּה", "הַיְּשָׁנָה", "בֵּית", "שַׁמַּי", "פּוֹסְלִין", "וּבֵית", "הִלֵּל", "מַכְשִׁירִין.", "וְאֵיזוֹ", "הִיא", "הַיְּשָׁנָה", "כָּל", "שֶׁעֲשָׂאָהּ", "קֹדֶם", "לֶחָג", "שְׁלשִׁים", "יוֹם.", "אֲבָל", "אִם", "עֲשָׂאָהּ", "לְשֵׁם", "הָחַג", "אֲפִילּוּ", "מִתְּחִילַּת", "הַשָּׁנָה", "כְּשֵׁירָה:"]
def paragraph2 : List String := ["הלכה:", "סוּכָּה", "הַיְּשָׁנָה", "בֵּית", "שַׁמַּי", "פּוֹסְלִין", "וּבֵית", "הִלֵּל", "מַכְשִׁירִין.", "תַּנֵּי.", "צָרִיךְ", "לְחַדֵּשׁ", "בָּהּ", "דָּבָר.", "חֲבֵרַיָיא", "אָמְרֵי.", "טֶפַח.", "רִבִּי", "יוֹסֵה", "אוֹמֵר.", "כָּל", "שֶׁהוּא.", "מָאן", "דְּאָמַר.", "כָּל", "שֶׁהוּא", "וּבִלְבַד", "עַל", "פְּנֵי", "כוּלָּהּ.", "אַף", "בְּמַצָּה", "כֵן.", "מַצָּה", "הַיְּשָׁנָה", "תַּפְלוּגְתָא", "דְבֵית", "שַׁמַּי", "וּדְבֵית", "הִלֵּל.", "אָמַר", "רִבִּי", "יוֹסֵה.", "דִּבְרֵי", "הַכֹּל", "הִיא.", "מִכֵּיוָן", "שֶׁלֹּא", "עֲשָׂאָהּ", "לְשֵׁם", "פֶּסַח", "דָּבָר", "בָּרִיא", "שֶׁלֹּא", "דִיקְדֵּק", "בָּהּ.", "סוּכַּת", "הָרוֹעִים", "סוּכַּת", "הַיּוֹצְרִים", "כְּשֵׁירָה.", "סוּכַּת", "הַכּוּתִים.", "עֲשׂוּיָה", "כְהִילְכָתָהּ", "כְּשֵׁירָה.", "שֶׁלֹּא", "כְהִילְכָתָהּ", "פְּסוּלָה."]

def words : List String := paragraph1 ++ paragraph2
abbrev isOld (daysBefore : Nat) (madeForFestival : Bool) : Bool := 30 ≤ daysBefore && !madeForFestival
abbrev enoughRenewal (yoseView : Bool) (fingerbreadths : Nat) : Bool := if yoseView then 0 < fingerbreadths else 4 ≤ fingerbreadths

theorem textualCase  :
    ((words.drop 12).take 5 = ["כָּל", "שֶׁעֲשָׂאָהּ", "קֹדֶם", "לֶחָג", "שְׁלשִׁים"]) ∧
    (isOld 30 false = true ∧ isOld 29 false = false ∧ isOld 300 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 41).take 3 = ["חֲבֵרַיָיא", "אָמְרֵי.", "טֶפַח."]) ∧
    (enoughRenewal false 3 = false ∧ enoughRenewal false 4 = true ∧ enoughRenewal true 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RenewingAnOldSukkah
