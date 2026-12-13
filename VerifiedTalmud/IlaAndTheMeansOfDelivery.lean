import VerifiedTalmud.Catalog
/-! 2:3:6–7. Treat control by the lead as enough for sale and physical possession of the whole as the additional proposed condition for delivery of the writ. Only control by the lead alone separates the tests. This leaves the question open. Model Rabbi Ila’s condition against detachment alongside the proposed whole-object test. Changing whether the writing was detached can affect the combined result only if the whole-object condition is satisfied. -/
namespace Talmud.IlaAndTheMeansOfDelivery
open Catalog

def paragraph6 : List String := ["עַל", "הֶעָלֶה", "שֶׁלַּזַּיִת.", "וְלֹא", "כִמְקוּרָע", "הוּא.", "אָמַר", "רִבִּי", "זְעִירָא.", "תַּנָּא", "בִּינָה", "שילוח.", "אֲפִילוּ", "כוֹתֵב.", "אֲנִי", "פְלוֹנִי", "מֶגָרֵשׁ", "אֶת", "אִשְׁתִי.", "כָּשֵׁר.", "וְאַתְיָיא", "כֵּיי", "דָּמַר", "רִבִּי", "אִילָא.", "אִם", "פִּירֵשׁ", "פָּסוּל.", "וְאִם", "לֹא", "פִירֵשׁ", "כָּשֵׁר."]
def paragraph7 : List String := ["עַל", "הַקֶּרֶן", "שֶׁלַּפָּרָה.", "מַתְנִיתָא", "כְּשֶׁאָמַר", "לָהּ.", "הֲרֵי", "גִיטֵּיךְ.", "אֲבֵל", "אִם", "אָמַר", "לָהּ.", "הֲרֵי", "גִיטֵּיךְ", "וְהַשְּׁאָר", "לִכְתוּבָּתֵיךְ.", "נִתְקַבְּלָה", "גִיטָּהּ", "וּכְתוּבָּתָהּ", "כְּאַחַת.", "אָמַר", "לָהּ.", "הֲרֵי", "גִיטֵּיךְ", "וּכְתוּבָּתֵךְ", "כְּאַחַת.", "רִבִּי", "זְעִירָא", "בָעֵי", "קוֹמֵי", "רִבִּי", "מָנָא.", "מָסַר", "לָהּ", "בַּמּוֹסִירָה", "מָהוּ.", "מִידַּת", "הַדִּין", "אַתְּ", "אָמַר", "נִקְנֶה", "הַמֶּקַח.", "וְהָכָא", "אַתְּ", "אָמַר", "הָכֵין.", "אוֹ", "שַׁנְיָיא", "הִיא.", "דִּכְתִיב", "וְנָתַן", "בְּיָדָהּ.", "עַד", "שֶׁיְּהֵא", "כּוּלּוֹ", "בְיָדָהּ."]

def words : List String := paragraph6 ++ paragraph7
def sale (whole lead : Bool) := whole || lead
def strictDelivery (whole lead : Bool) := sale whole lead && whole

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 23).take 2 = ["רִבִּי", "אִילָא."]) else
  false

theorem textualCase (w l : Bool) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 64).take 4 = ["מָסַר", "לָהּ", "בַּמּוֹסִירָה", "מָהוּ."] ∧
     (words.drop 68).take 6 = ["מִידַּת", "הַדִּין", "אַתְּ", "אָמַר", "נִקְנֶה", "הַמֶּקַח."] ∧
     (words.drop 84).take 4 = ["עַד", "שֶׁיְּהֵא", "כּוּלּוֹ", "בְיָדָהּ."]) ∧
    (sale w l ≠ strictDelivery w l ↔ l = true ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases l <;> decide

theorem consequence (w l : Bool) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 25).take 3 = ["אִם", "פִּירֵשׁ", "פָּסוּל."] ∧
     (words.drop 28).take 4 = ["וְאִם", "לֹא", "פִירֵשׁ", "כָּשֵׁר."] ∧
     (words.drop 84).take 4 = ["עַד", "שֶׁיְּהֵא", "כּוּלּוֹ", "בְיָדָהּ."]) ∧
    ((strictDelivery w l && !true) ≠ (strictDelivery w l && !false) ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases l <;> decide

end Talmud.IlaAndTheMeansOfDelivery
