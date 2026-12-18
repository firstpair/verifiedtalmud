import VerifiedTalmud.Catalog
/-! 4:4:7. Kinds: 0 capers, 1 buds, 2 ripe fruit. Not. -/
namespace Talmud.CapersAndBuds
open Catalog

def words : List String := ["הַקַּפָּרִס", "וְהַתִּמְרוֹת", "מִין", "אֶחָד", "הֵן.", "מְעַשֵּׂר", "מִקַּפָּרִס", "עַל", "הַתִּמְרוֹת", "וּמִן", "הַתִּמְרוֹת", "עַל", "הַקַּפָּרִס.", "אֲבָל", "לֹא", "מֵהֶן", "עַל", "הָאֲבִיּוֹנוֹת", "וּמִן", "הָאֲבִיּוֹנוֹת", "עֲלֵיהֶן.", "אֲבִיּוֹנוֹת", "נוֹתְנִין", "עֲלֵיהֶן", "חוֹמְרֵי", "אִילָּן", "וְחוֹמְרֵי", "זְרָעִין.", "וּלְיֵידֶה", "מִילָּה", "שֶׁאִם", "הָיְתָה", "שְׁנִיָּיה", "נִכְנֶסֶת", "לִשְׁלִישִית", "שֶׁהוּא", "מַפְרִישׁ", "וּפוֹדֵהוּ", "וְנוֹתְנוֹ", "לֶעָנִי."]

abbrev tithesFor2818 (a b : Nat) : Bool := a < 2 && b < 2

theorem textualCase  :
    ((words.drop 0).take 5 = ["הַקַּפָּרִס", "וְהַתִּמְרוֹת", "מִין", "אֶחָד", "הֵן."]) ∧
    (tithesFor2818 0 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 8 = ["אֲבָל", "לֹא", "מֵהֶן", "עַל", "הָאֲבִיּוֹנוֹת", "וּמִן", "הָאֲבִיּוֹנוֹת", "עֲלֵיהֶן."]) ∧
    (tithesFor2818 0 2 = false ∧ tithesFor2818 2 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CapersAndBuds
