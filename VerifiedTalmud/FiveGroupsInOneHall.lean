import VerifiedTalmud.Catalog
/-! 6:6:1–2. The flag selects the view of the House of Hillel; the House of Shammai require one for each group. The flags record partitions reaching the ceiling and partnership in dough and dishes. Rebbi Ashian (written שיין) then asks about groups in separate rooms. -/
namespace Talmud.FiveGroupsInOneHall
open Catalog

def paragraph1 : List String := ["משנה:", "חָמֵשׁ", "חֲבוּרוֹת", "שֶׁשָּׁבְתוּ", "בִטְרִיקְלִין", "אֶחָד", "בֵּית", "שַׁמַּאי", "אוֹמְרִים", "עֵירוּב", "לְכָל", "חֲבוּרָה", "וַחֲבוּרָה.", "וּבֵית", "הִלֵּל", "אוֹמְרִים", "עֵירִוּב", "אֶחָד", "לְכוּלָּן.", "וּמוֹדִין", "שֶׁאִם", "מִקְצָתָן", "שְׁרוּיִין", "בַּחֲדָרִים", "אוֹ", "בָעֲלִיוֹת", "שֶׁהֵן", "צְרִיכִין", "עֵירוּב", "לְכָל", "חֲבוּרָה", "וַחֲבוּרָה:"]
def paragraph2 : List String := ["הלכה:", "פיס׳.", "חָמֵשׁ", "חֲבוּרוֹת", "שֶׁשָּׁבְתוּ", "בִטְרִיקְלִין", "כול׳.", "טְרִיקְלִין", "לִפְנֵיהֶם", "כְּחָצֵר", "שֶׁלְבָּתִּים.", "הָיוּ", "שָׁם", "פַּפִּילְיוֹנוֹת.", "כְּמִי", "שֵׁהֵן", "בָּתִּים.", "מָה", "נָן", "קַיָימִין.", "אִם", "בְּשֶׁהָיוּ", "פַּפִּילְיוֹנוֹת", "מַגִּיעוֹת", "עַד", "הַקּוֹרוֹת.", "כָּל", "עַמָּא", "מוֹדֵיי", "שֶׁהֵן", "מְעָרְבִין", "עֵירוּב", "לְכָל", "חֲבוּרָה", "וַחֲבוּרָה.", "אֵין", "שָׁם", "פַּפִּילְיוֹנוֹת", "מַגִּיעוֹת", "עַד", "הַקּוֹרוֹת.", "כָּל", "עַמָּא", "מוֹדֵיי", "שֶׁמְעָרְבִין", "עֵירוּב", "אֶחָד", "לְכוּלָּן.", "אֶלָּא", "כֵן", "אֲנָן", "קַיָימִין", "בְּשֶׁהָיוּ", "פַּפִּילְיוֹנוֹת", "גְּבוֹהוֹת", "עֲשָׂרָה.", "שָׁוִין", "שֶׁאִם", "הָיוּ", "שׁוּתָפִין", "בָּעִיסָּה", "וּבְתַבְשִׁיל", "שֶׁהֵן", "מְעָרְבִין", "עֵירוּב", "אֶחָד", "לְכוּלָּן.", "רִבִּי", "שִׁיָין", "בָּעֵי.", "מֵעַתָּה", "אֲפִילוּ", "מִקְצָתָן", "שְׁרוּיִין", "בַּחֲדָרִים", "אוֹ", "בָעֲלִיּוֹת."]

def words : List String := paragraph1 ++ paragraph2
abbrev erubCount (groups : Nat) (hillel : Bool) : Nat := if hillel then 1 else groups
abbrev separateErub (partitionsToCeiling partnersInDough : Bool) := partitionsToCeiling && !partnersInDough

def inPassage (p : Person) : Bool :=
  if p = «rebbi-ashian» then decide ((words.drop 99).take 3 = ["רִבִּי", "שִׁיָין", "בָּעֵי."]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rebbi-ashian» = true ∧
     (words.drop 13).take 6 = ["וּבֵית", "הִלֵּל", "אוֹמְרִים", "עֵירִוּב", "אֶחָד", "לְכוּלָּן."]) ∧
    (erubCount 5 h = 1 ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (p d : Bool) :
    (inPassage «rebbi-ashian» = true ∧
     (words.drop 88).take 6 = ["שָׁוִין", "שֶׁאִם", "הָיוּ", "שׁוּתָפִין", "בָּעִיסָּה", "וּבְתַבְשִׁיל"]) ∧
    (separateErub p d = true ↔ p = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases d <;> decide

end Talmud.FiveGroupsInOneHall
