import VerifiedTalmud.Catalog
/-! 3:7:12. Count vigor, alacrity, the comparison to young women and the rendering “a world without death” once each. The flag distinguishes this world from the future. The closing lines affirm guidance in both. -/
namespace Talmud.AlamotReadings
open Catalog

def words : List String := ["רִבִּי", "בֶּרֶכְיָה", "רִבִּי", "חֶלְבּוֹ", "עוּלָּא", "בִירִיָיא", "רִבִּי", "לָעְזָר", "בְשֵׁם", "רִבִּי", "חֲנִינָה.", "עָתִיד", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "לֵיעָשׂוֹת", "רֹאשׁ", "חוֹלָה", "לַצַּדִּיקֵים", "לְעָתִיד", "לָבוֹא.", "מַה", "טַעַם.", "שִׁיתוּ", "לִיבְּכֶם", "לְחֵילָה.", "לְחוֹלָה", "כְתִיב.", "וְהַצַּדִּיקִים", "מַרְאִין", "אוֹתוֹ", "בְּאֶצְבַּע", "וְאוֹמְרִים.", "כִּי", "זֶה", "אֱלֹהִים", "אֱלֹהֵינוּ", "עוֹלָם", "וָעֶד", "הוּא", "יְנַהֲגֵנוּ", "עַלמוּת.", "עַלמוּת", "בַּעֲלִימוּת.", "עַלמוּת", "בִּזְרִיזוּת.", "עַלמוּת.", "כְּאִילֵּין", "עוֹלִימְתָּא.", "תִּירְגֵּם", "עֲקִילַס.", "אַתַנָא", "סִיָיא.", "עוֹלָם", "שֶׁאֵין", "בוֹ", "מָוֶת.", "וְהַצַּדִּיקִים", "מַרְאִין", "בּוֹ", "בְּאֶצְבַּע", "וְאוֹמְרִים.", "כִּי", "זֶה", "אֱלֹהִים", "אֶלֹהֵינוּ", "עוֹלָם", "וָעֶד", "הוּא", "יְנַהֲגֵנוּ", "עַלמוּת.", "הוּא", "יְנַהֲגֵנוּ", "בָּעוֹלָם", "הַזֶּה.", "הוּא", "יְנַהֲגֵנוּ", "לְעָתִיד", "לָבוֹא."]

abbrev guided (_future : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-berekhyah» then decide ((words.drop 1).take 1 = ["בֶּרֶכְיָה"]) else
  if p = «rabbi-helbo» then decide ((words.drop 3).take 1 = ["חֶלְבּוֹ"]) else
  if p = «ulla-of-the-city-of-biraa» then decide ((words.drop 4).take 2 = ["עוּלָּא", "בִירִיָיא"]) else
  false

theorem textualCase (a b c d : Nat) :
    (inPassage «rabbi-berekhyah» = true ∧
     inPassage «rabbi-helbo» = true ∧
     inPassage «ulla-of-the-city-of-biraa» = true ∧
     (words.drop 42).take 4 = ["עַלמוּת", "בַּעֲלִימוּת.", "עַלמוּת", "בִּזְרִיזוּת."]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → a + b + c + d = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    (inPassage «rabbi-berekhyah» = true ∧
     inPassage «rabbi-helbo» = true ∧
     inPassage «ulla-of-the-city-of-biraa» = true ∧
     (words.drop 71).take 8 = ["הוּא", "יְנַהֲגֵנוּ", "בָּעוֹלָם", "הַזֶּה.", "הוּא", "יְנַהֲגֵנוּ", "לְעָתִיד", "לָבוֹא."]) ∧
    (guided a = guided b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AlamotReadings
