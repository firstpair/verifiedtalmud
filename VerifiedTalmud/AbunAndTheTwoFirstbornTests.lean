import VerifiedTalmud.Catalog
/-! 2:6:1–2. Model only the two exceptions in the Mishnah. Exchanging the parental designations while holding the separate bondwoman exception fixed changes the test for different designations only if that exception is absent. A firstborn designation shared by both purposes cannot encode the reported split between inheritance and the priestly obligation. The example rules out the implication from the former to the latter. -/
namespace Talmud.AbunAndTheTwoFirstbornTests
open Catalog

def paragraph1 : List String := ["משנה:", "מִי", "שֶׁיֵּשׁ", "לוֹ", "בֵּן", "מִכָּל", "מָקוֹם", "פּוֹטֵר", "אֶת", "אֵשֶׁת", "אָבִיו", "מִן", "הַיִיבּוּם", "וְחַיָיב", "עַל", "מַכָּתוֹ", "וְעַל", "קִלְלָתוֹ", "וּבְנוֹ", "לוֹ", "לְכָל", "דָּבָר", "חוּץ", "מִמִּי", "שֶׁיֵּשׁ", "לוֹ", "מִן", "הַשִּׁפְחָה", "וּמִן", "הַנָּכְרִית."]
def paragraph2 : List String := ["הלכה:", "מִי", "שֶׁיֵּשׁ", "לוֹ", "בֵּן", "מִכָּל", "מָקוֹם", "כול׳.", "רִבִּי", "אָבִין", "בָּעֵי", "וּבְנוֹ", "לְכָל", "דָּבָר.", "אֲפִילוּ", "לְפִירְיָיה", "וְרִבְיָיה.", "וְלֹא", "שַׁנְיָיה", "בֵּן", "גוֹי", "שֶׁבָּא", "עַל", "בַּת", "יִשְׂרָאֵל", "וְיָלְדָה.", "בֵּן", "יִשְׂרָאֵל", "שֶׁבָּא", "עַל", "גוֹיָה", "וְיָלְדָה.", "משום", "בתיִשְׂרָאֵל", "וְיָלְדָה.", "בְּכוֹר", "לְנַחֲלָה", "וְאֵינוֹ", "בְּכוֹר", "לַכֹּהֵן."]

def words : List String := paragraph1 ++ paragraph2
def child (motherIsraelite bondwoman : Bool) := motherIsraelite && !bondwoman
def statuses (heir priest : Bool) := (heir,priest)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abun-jerusalem» then decide ((words.drop 38).take 2 = ["רִבִּי", "אָבִין"]) else
  false

theorem textualCase (m f b : Bool) :
    (inPassage «rabbi-abun-jerusalem» = true ∧
     (words.drop 22).take 8 = ["חוּץ", "מִמִּי", "שֶׁיֵּשׁ", "לוֹ", "מִן", "הַשִּׁפְחָה", "וּמִן", "הַנָּכְרִית."] ∧
     (words.drop 49).take 7 = ["בֵּן", "גוֹי", "שֶׁבָּא", "עַל", "בַּת", "יִשְׂרָאֵל", "וְיָלְדָה."] ∧
     (words.drop 56).take 6 = ["בֵּן", "יִשְׂרָאֵל", "שֶׁבָּא", "עַל", "גוֹיָה", "וְיָלְדָה."]) ∧
    (child m b ≠ child f b ↔ m ≠ f ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases f <;> cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-abun-jerusalem» = true ∧
     (words.drop 65).take 5 = ["בְּכוֹר", "לְנַחֲלָה", "וְאֵינוֹ", "בְּכוֹר", "לַכֹּהֵן."] ∧
     (words.drop 41).take 3 = ["וּבְנוֹ", "לְכָל", "דָּבָר."]) ∧
    (¬ ∃ x, statuses x x = statuses true false) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨x,h⟩; cases x <;> contradiction

end Talmud.AbunAndTheTwoFirstbornTests
