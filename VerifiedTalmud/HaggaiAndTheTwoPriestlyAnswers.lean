import VerifiedTalmud.Catalog
/-! 5:2:7. Starting the garment at degree one, three further steps reach degree four. A standard that accepts the first three links but excludes the terminal one has a unique maximum degree. The first answer denies the fourth degree and the second is counted correct. Exactly one answer is correct if and only if the fourth degree already applies. The report in Rabbi Yoḥanan’s name questions that timing. -/
namespace Talmud.HaggaiAndTheTwoPriestlyAnswers
open Catalog

def words : List String := ["תַּמָּן", "אָמְרִין.", "שְׁתֵּי", "שְׁאֵילוֹת", "שָׁאֲלָן", "חַגַּי", "הַנָּבִיא.", "אַחַת", "הֵשִׁיבוּ", "אוֹתוֹ", "כָּרָאוּי", "וְאַחַת", "לֹא", "הֵשִׁיבוּ", "לֹוֹ", "כָרָאוּי.", "הֵן", "יִשָּׂא", "אִישׁ", "בְּשַׂר", "קוֹדֶשׁ", "בִּכְנַף", "בִּגְדוֹ.", "כְּנַף", "תְּחִילָּה.", "בְּשַׂר", "קוֹדֶשׁ", "שֵׁינִי.", "לֶחֶם", "וְנָזִיד", "שְׁלִישִׁי.", "וְיַיִן", "וְשֶׁמֶן", "וּמַאֲכָל", "רְבִיעִי.", "וְכִי", "יֵשׁ", "רְבִיעִי", "בַקּוֹדֶשׁ.", "וַיַּעֲנוּ", "הַכֹּהֲנִים", "וַיֹּאמְרוּ", "לֹא.", "לֹא", "הֵשִׁיבוּ", "אוֹתוֹ", "כָרָאוּי.", "שֶׁיֵּשׁ", "רְבִיעִי", "בַקּוֹדֶשׁ.", "וַיֹּאמֶר", "חַגַּי", "אִם", "יִגַּע", "טְמֵא", "נֶפֶשׁ", "בְּכָל", "אֵלֶּה", "הַיִּטְמָא.", "אִם", "תִּהְיֶה", "כְּנַף", "טְמֵא", "נֶפֶשׁ", "וְנָגְעָה", "בְּכָל", "אֵלֶּה.", "הַיִּטְמָא.", "וַיַּעֲנוּ", "הַכֹּהֲנִים", "וַיֹּאמְרוּ", "יִטְמָא.", "הֵשִׁיבוּ", "אוֹתוֹ", "כָרָאוּי.", "דָּמַר", "רִבִּי", "יִרְמְיָה", "רִבִּי", "חִיָיה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "קוֹדֶם", "עַד", "שֶׁלּא", "גָזְרוּ", "רְבִיעִי", "בַקּוֹדֶשׁ", "שָׁאֲלָן.", "וְלָמָּה", "הוּא", "מְקַלְלָן.", "כְּאִינַּשׁ", "דְּבָעֵי", "עִילָּה", "עַל", "חַבְרֵיהּ.", "וּבֵיתָא", "מַה", "אִכְפַּת", "לָהּ.", "לֹא", "דוּ", "אָמַר", "וַאֲשֶׁר", "יַקְרִיבוּ", "שָׁם", "טָמֵא", "הוּא.", "כְּמַה", "דָמַר", "רִבִּי", "סִימוֹן", "בַּר", "זַבְדִּי.", "גּוּלְגּוֹלְתּוֹ", "שֶׁלָּאָרְנָן", "הַיְּבוּסִי", "מָצְאוּ", "תַּחַת", "הַמִּזְבֵּחַ."]

def score (fourth : Bool) := (if fourth then 0 else 1) + 1
def reaches (limit : Nat) := 1+1+1+1 ≤ limit

def inPassage (p : Person) : Bool :=
  if p = «haggai» then decide ((words.drop 5).take 2 = ["חַגַּי", "הַנָּבִיא."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 81).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 76).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «haggai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 23).take 12 = ["כְּנַף", "תְּחִילָּה.", "בְּשַׂר", "קוֹדֶשׁ", "שֵׁינִי.", "לֶחֶם", "וְנָזִיד", "שְׁלִישִׁי.", "וְיַיִן", "וְשֶׁמֶן", "וּמַאֲכָל", "רְבִיעִי."] ∧
     (words.drop 47).take 3 = ["שֶׁיֵּשׁ", "רְבִיעִי", "בַקּוֹדֶשׁ."]) ∧
    ((3 ≤ n ∧ ¬ reaches n) ↔ n = 3) := by
  refine ⟨by decide, ?_⟩
  unfold reaches
  omega

theorem consequence (fourth : Bool) :
    (inPassage «haggai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 7).take 9 = ["אַחַת", "הֵשִׁיבוּ", "אוֹתוֹ", "כָּרָאוּי", "וְאַחַת", "לֹא", "הֵשִׁיבוּ", "לֹוֹ", "כָרָאוּי."] ∧
     (words.drop 83).take 7 = ["קוֹדֶם", "עַד", "שֶׁלּא", "גָזְרוּ", "רְבִיעִי", "בַקּוֹדֶשׁ", "שָׁאֲלָן."]) ∧
    (score fourth = 1 ↔ fourth = true) := by
  refine ⟨by decide, ?_⟩
  cases fourth <;> decide

end Talmud.HaggaiAndTheTwoPriestlyAnswers
