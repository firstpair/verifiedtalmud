import VerifiedTalmud.Catalog
/-! 2:3:2. The discussion following Rabbi Ḥizkiya and Rabbi Ammi distinguishes actual prostration from remaining for its duration. Below the time threshold only the former can suffice. Looking at two stays separately without actual prostration, only the second passes the time test exactly when the threshold lies strictly above the first and at most at the second. -/
namespace Talmud.AmmiSanctuaryDuration
open Catalog

def words : List String := ["הלכה:", "נִיטְמָא", "בָעֲזָרָה", "כול׳.", "רִבִּי", "חִזְקִיָּה", "רִבִּי", "אִמִּי", "בְשֵׁם", "רִבִּי", "לָעְזָר.", "כָּתוֹב", "אֶחָד", "אוֹמֵר", "אֶת", "מִשְׁכַּן", "יְי", "טִמֵּא", "וְכָתוּב", "אַחֵר", "אוֹמֵר", "אֶת", "מִקְדַּשׁ", "יְי", "טִמֵּא.", "הָא", "כֵיצַד.", "לִיתֵּן", "חֶלֶק", "בֵּין", "לַמִּיטָּמֵא", "בִפְנִים", "לַמִּיטָּמֵא", "בַחוּץ.", "מִיטָּמֵא", "בִפְנִים", "עַד", "שֶׁיַּכְנִיס", "רֹאשׁוֹ", "וְרוּבּוֹ.", "מִיטָּמֵא", "בַחוּץ", "עַד", "שֶׁיִּשְׁהֶא", "כְדֵי", "הִשְׁתַּחֲוָיָה.", "נִיטְמָא", "בִפְנִים", "וְנִכְנָס", "לִפְנַיי", "וְלִפְנִים.", "נִישְׁמְעִינָהּ", "מֵהָדָא.", "הִשְׁתַּחֲוָה", "אוֹ", "שֶׁשָּׁהָה", "כְדֵי", "הִשְׁתַּחֲוָיָיה.", "וְכֵיוָן", "שֶׁשָּׁהָא", "לָאו", "כְמִי", "שֶׁהִכְנִיס", "רֹאשׁוֹ", "וְרוּבּוֹ.", "וְתֵימַר.", "עַד", "שֶׁיִּשְׁהֶא", "כְדֵי", "הִשְׁתַּחֳוָיָיה.", "וָכָא", "עַד", "שֶׁיִּשְׁהֶא", "כְדֵי", "הִשְׁתַּחֳוָיָיה.", "הֵיךְ", "עֲבִידָא.", "עַל", "אֵי", "זֶה", "מֵהֶן", "מִתְחַיֵיב.", "עַל", "הָרִאשׁוֹנָה", "אוֹ", "עַל", "הָאַחֲרוֹנָה.", "חֲבֵרַיָיא", "אָמְרִין.", "עַל", "הָרִאשׁוֹנָה.", "אֲמַר", "לוֹן", "רִבִּי", "יוֹסֵי.", "אָמְרֵי", "לֵיהּ.", "צֵא.", "וְתֵימַר.", "עַל", "הָרִאשׁוֹנָה.", "אֶלָּא", "כִי", "נָן", "קַיָימִין", "עַל", "הָאַחֲרוֹנָה."]

def sufficient (bowed : Bool) (duration limit : Nat) := bowed = true ∨ limit ≤ duration

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hizkiyah» then decide ((words.drop 4).take 2 = ["רִבִּי", "חִזְקִיָּה"]) else
  if p = «rabbi-ammi» then decide ((words.drop 6).take 2 = ["רִבִּי", "אִמִּי"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 8).take 3 = ["בְשֵׁם", "רִבִּי", "לָעְזָר."]) else
  false

theorem textualCase (d k : Nat) :
    (inPassage «rabbi-hizkiyah» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 53).take 5 = ["הִשְׁתַּחֲוָה", "אוֹ", "שֶׁשָּׁהָה", "כְדֵי", "הִשְׁתַּחֲוָיָיה."] ∧
     (words.drop 65).take 5 = ["וְתֵימַר.", "עַד", "שֶׁיִּשְׁהֶא", "כְדֵי", "הִשְׁתַּחֳוָיָיה."]) ∧
    (d < k → (sufficient true d k ∧ ¬ sufficient false d k)) := by
  refine ⟨by decide, ?_⟩
  simp [sufficient] <;> omega

theorem consequence (a b k : Nat) :
    (inPassage «rabbi-hizkiyah» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 70).take 5 = ["וָכָא", "עַד", "שֶׁיִּשְׁהֶא", "כְדֵי", "הִשְׁתַּחֳוָיָיה."] ∧
     (words.drop 82).take 5 = ["עַל", "הָרִאשׁוֹנָה", "אוֹ", "עַל", "הָאַחֲרוֹנָה."]) ∧
    ((¬ sufficient false a k ∧ sufficient false b k) ↔ a < k ∧ k ≤ b) := by
  refine ⟨by decide, ?_⟩
  simp [sufficient]

end Talmud.AmmiSanctuaryDuration
