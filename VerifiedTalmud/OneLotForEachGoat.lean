import VerifiedTalmud.Catalog
/-! 4:1:5. The variables count the lots for the Eternal and for Azazel. The verse says one lot for each, so doubling is excluded. There is only one lot for the Eternal and only one for Azazel. -/
namespace Talmud.OneLotForEachGoat
open Catalog

def words : List String := ["אָמְרָה", "הַתּוֹרָה", "גּוֹרָלוֹת.", "גּוֹרָלוֹת", "שֶׁלְּכָל", "דָּבָר.", "יְכוֹל", "יִתֵּן", "שְׁנֵי", "גּוֹרָלוֹת", "עַל", "זֶה", "וְּשְׁנֵי", "גּוֹרָלוֹת", "עַל", "זֶה.", "תַּלְמוּד", "לוֹמַר", "גּוֹרָלוֹת", "גּוֹרָל", "אֶחָד", "לַיי", "וְגוֹרָל", "אֶחָד", "לַעֲזָאזֵל.", "יְכוֹל", "יִתֵּן", "שֶׁלְשֵׁם", "וְשֶׁלְעַזָּאזֵל", "עַל", "זֶה", "וְשֶׁלְשֵׁם", "וְשֶׁלְעַזָּאזֵל", "עַל", "זֶה.", "תַּלְמוּד", "לוֹמַר", "גּוֹרָל.", "וְלֹא", "דָא", "קַדְמִיָיתָא.", "כֵּינִי.", "יְכוֹל", "מִשֶּׁהוּא", "נוֹתֵן", "שֶׁלְשֵׁם", "עַל", "שֶׁלְשֵׁם", "וְשֶׁלְעַזָּאזֵל", "עַל", "שֶׁלְעַזָּאזֵל", "יַחֲזוֹר", "וְיַחֲלִיף.", "תַּלְמוּד", "לוֹמַר", "גּוֹרָל", "אֶחָד", "לַיי.", "אֵין", "כָּאן", "לַשֵּׁם", "אֶלָּא", "אֶחָד.", "וְגוֹרָל", "אֶחָד", "לַעֲזָאזֵל.", "וְאֵין", "כָּאן", "לַעֲזָאזֵל", "אֶלָּא", "אֶחָד."]

abbrev lotsUsed (forTheEternal forAzazel : Nat) : Nat := forTheEternal + forAzazel

theorem textualCase (e a : Nat) :
    ((words.drop 6).take 10 = ["יְכוֹל", "יִתֵּן", "שְׁנֵי", "גּוֹרָלוֹת", "עַל", "זֶה", "וְּשְׁנֵי", "גּוֹרָלוֹת", "עַל", "זֶה."]) ∧
    (e = 2 → a = 2 → lotsUsed e a ≠ 2) := by
  refine ⟨by decide, ?_⟩
  unfold lotsUsed
  omega

theorem consequence (e a : Nat) :
    ((words.drop 58).take 5 = ["אֵין", "כָּאן", "לַשֵּׁם", "אֶלָּא", "אֶחָד."]) ∧
    (e = 1 → a = 1 → lotsUsed e a = 2) := by
  refine ⟨by decide, ?_⟩
  unfold lotsUsed
  omega

end Talmud.OneLotForEachGoat
