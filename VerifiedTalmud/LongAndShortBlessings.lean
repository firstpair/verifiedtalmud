import VerifiedTalmud.Catalog
/-! 1:5:10. Count the New Year, the Day of Atonement and the public fast as the three named occasions. The first flag marks a blessing of the kind that should be short. The second marks that it was lengthened. -/
namespace Talmud.LongAndShortBlessings
open Catalog

def words : List String := ["אֵלּוּ", "בְּרָכוֹת", "שֶׁמַּאֲרִיכִין", "בָּהֶן", "בִּרְכוֹת", "רֹאשׁ", "הַשָּׁנָה", "וְיוֹם", "הַכִּפּוּרִים", "וּבִרְכוֹת", "תַּעֲנִית", "צִיבּוּר.", "מִבִּרְכוֹתָיו", "אָדָם", "נִיכַּר", "אִם", "תַּלְמִיד", "חָכָם", "הוּא", "אִם", "בּוּר", "הוּא.", "אֵלּוּ", "בְּרָכוֹת", "שֶׁמְּקַצְּרִין", "בָּהֶן", "הַמְּבָרֵךְ", "עַל", "הַמִּצְוֹת", "וְעַל", "הַפֵּירוֹת", "וּבִרְכַּת", "הַזִּימּוּן", "וּבְרָכָה", "אַחֲרוֹנָה", "שֶׁל", "בִּרְכַּת", "הַמָּזוֹן", "אַחַר", "הַמָּזוֹן.", "הָא", "כָּל", "שְׁאָר", "הַבְּרָכוֹת", "אָדָם", "מַאֲרִיךְ.", "אָמַר", "חִזְקִיָּה", "מִן", "מַה", "דְתַנִּי", "הַמַּאֲרִיךְ", "הֲרֵי", "זֶה", "מְגוּנֶּה", "וְהַמְּקַצֵּר", "הֲרֵי", "זֶה", "מְשׁוּבָּח", "הֲדָא", "אָמְרָה", "שֶׁאֵין", "זֶה", "כְּלָל.", "תַּנִּי", "צָרִיךְ", "לְהַאֲרִיךְ", "בְּגוֹאֵל", "יִשְׂרָאֵל", "בְּתַעֲנִית.", "הָא", "בְשֵׁשׁ", "שֶׁהוּא", "מוֹסִיף", "אֵינוֹ", "מַאֲרִיךְ.", "אָמַר", "רִבִּי", "יוֹסֵה", "שֶׁלֹּא", "תאֹמַר", "הוֹאִיל", "וְהוּא", "מֵעֵין", "שְׁמוֹנָה", "עֶשְׂרֵה", "לֹא", "יַאֲרִיךְ", "בָּהּ.", "לְפוּם", "כֵּן", "צָרִיךְ", "מֵימַר", "צָרִיךְ", "לְהַאֲרִיךְ", "בְּגוֹאֵל", "יִשְׂרָאֵל", "בְּתַעֲנִית."]

abbrev blamed (shortKind lengthened : Bool) := shortKind && lengthened

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 47).take 1 = ["חִזְקִיָּה"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 4).take 8 = ["בִּרְכוֹת", "רֹאשׁ", "הַשָּׁנָה", "וְיוֹם", "הַכִּפּוּרִים", "וּבִרְכוֹת", "תַּעֲנִית", "צִיבּוּר."]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (k l : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 51).take 4 = ["הַמַּאֲרִיךְ", "הֲרֵי", "זֶה", "מְגוּנֶּה"]) ∧
    (blamed k l = true ↔ k = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases l <;> decide

end Talmud.LongAndShortBlessings
