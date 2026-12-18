import VerifiedTalmud.Catalog
/-! 4:1:2. Separate a label on the lot from a color assigned by an oral declaration. The second condition asks whether the label endures. The passage infers engraving. Apply both criteria independently to each lot, assuming the two designations are correct. The choice of basket or urn does not enter the identification test. -/
namespace Talmud.TheLotsMustIdentifyThemselves
open Catalog

def words : List String := ["הלכה:", "טָרַף", "בַּקַּלְפֵּי", "כול׳.", "לֹא", "סוֹף", "דָּבָר", "קַלְפֵּי", "אֶלָּא", "אֲפִילוּ", "קַלָּתוֹת.", "וְלָמָּה", "אָמְרוּ", "קַלְפֵּי.", "כְּדֵי", "לַעֲשׂוֹת", "פּוֹמְבֵּי", "לַדָּבָר.", "וְיָבִיא", "שְׁנֵי", "חוּטִין.", "אֶחָד", "שְׁחוֹר", "וְאֶחָד", "לָבָן.", "וְיִקְשׁוֹר", "עֲלֵיהֶם", "וְיֹאמַר.", "זֶה", "לַשֵּׁם", "וְזֶה", "לָעַזָּאזֵל.", "תַּלְמוּד", "לוֹמַר", "גּוֹרָל", "אֶחָד", "לַיי.", "שֶׁיְּהֵא", "נִיכָּר", "שֶׁהוּא", "לַיי.", "וְגוֹרָל", "אֶחָד", "לַעֲזָאזֵל.", "שֶׁיְּהֵא", "נִיכָּר", "שֶׁהוּא", "לָעַזָּאזֵל.", "וְיָבִיא", "שְׂנֵי", "צְרוֹרוֹת.", "אֶחָד", "שְׁחוֹר", "וְאֶחָד", "לָבָן.", "[וְיִתֵּן", "עֲלֵיהֶם]", "וְיֹאמַר.", "זֶה", "לַשֵּׁם", "וְזֶה", "לָעַזָּאזֵל.", "תַּלְמוּד", "לוֹמַר", "גּוֹרָל", "אֶחָד", "לַיי.", "[שֶׁיְּהֵא", "נִיכָּר", "שֶׁהוּא", "לַיי.", "וְגוֹרָל", "אֶחָד", "לַעֲזָאזֵל.", "שֶׁיְּהֵא", "נִיכָּר", "שֶׁהוּא", "לַעֲזָאזֵל.", "וְיִכְתּוֹב", "עֲלֵיהֶם", "וְיֹאמַר.", "זֶה", "לַיי", "וְזֶה", "לָעַזָּאזֵל.", "תַּלְמוּד", "לוֹמַר", "גּוֹרָל", "אֶחָד", "לַיי.]", "שֶׁיְּהֵא", "מוֹכִיחַ", "עַל", "עַצָמוֹ", "שֶׁהוּא", "לַיי", "לְעוֹלָם.", "וְגוֹרָל", "אֶחָד", "לַעֲזָאזֵל.", "שֶׁיְּהֵא", "מוֹכִיחַ", "עַל", "עַצָמוֹ", "שֶׁהוּא", "לָעַזָּאזֵל", "לְעוֹלָם.", "הָדָא", "אָמְרָה.", "חֲקוּקִים", "הָיוּ."]

abbrev lot1862 (intrinsic lasting : Bool) := intrinsic && lasting

theorem textualCase (i d : Bool) :
    ((words.drop 37).take 4 = ["שֶׁיְּהֵא", "נִיכָּר", "שֶׁהוּא", "לַיי."] ∧
     (words.drop 90).take 7 = ["שֶׁיְּהֵא", "מוֹכִיחַ", "עַל", "עַצָמוֹ", "שֶׁהוּא", "לַיי", "לְעוֹלָם."]) ∧
    (lot1862 i d ≠ i ↔ i = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases d <;> decide

theorem consequence (a b c d : Bool) :
    ((words.drop 90).take 7 = ["שֶׁיְּהֵא", "מוֹכִיחַ", "עַל", "עַצָמוֹ", "שֶׁהוּא", "לַיי", "לְעוֹלָם."] ∧
     (words.drop 100).take 7 = ["שֶׁיְּהֵא", "מוֹכִיחַ", "עַל", "עַצָמוֹ", "שֶׁהוּא", "לָעַזָּאזֵל", "לְעוֹלָם."]) ∧
    ((lot1862 a b = true ∧ (lot1862 a b && lot1862 c d) = false) ↔ a = true ∧ b = true ∧ (c = false ∨ d = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

end Talmud.TheLotsMustIdentifyThemselves
