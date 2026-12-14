import VerifiedTalmud.Catalog
/-! 4:4:2–3. The flags record an explicit instruction and the agent’s knowledge of the owner’s practice. The owner usually gives one in fifty. A total of 1200 quarters is assumed here because it yields the six and four quarters the text states for one in forty and one in sixty. -/
namespace Talmud.TerumaTenthMoreOrLess
open Catalog

def paragraph2 : List String := ["הלכה:", "עַד", "כְּדוֹן", "כְּשֶׁאָמַר", "לוֹ", "צֵא", "וּתְרוֹם", "לְדַעְתִּי.", "הָיָה", "יוֹדֵעַ", "דַּעְתּוֹ", "שֶׁל", "בַּעַל", "הַבַּיִת", "וְלֹא", "אָמַר", "לוֹ", "צֵא", "וּתְרוֹם", "לְדַעְתִּי.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא", "אִם", "אֵינוֹ", "יוֹדֵעַ", "דַּעְתּוֹ", "שֶׁל", "בַּעַל", "הַבַּיִת.", "מִפְּנֵי", "שֶׁאֵינוֹ", "יוֹדֵעַ", "הָא", "יוֹדֵעַ", "אַף", "עַל", "פִּי", "שֶׁלֹּא", "אָמַר", "לוֹ", "כְּמִי", "שֶׁאָמַר", "לוֹ."]
def paragraph3 : List String := ["אָמַר", "רִבִּי", "בּוּן", "בַּר", "כַּהֲנָא", "הַפּוֹחֵת", "אֶחָד", "מֵעֲשָׂרָה", "תְּרוּמָה", "וְהַמּוֹסִיף", "אֶחָד", "מֵעֲשָׂרָה", "תְּרוּמָה.", "אֲבָל", "לֹא", "לְחוּלִין", "שֶׁאֵין", "הַפְּחָת", "וְהַתּוֹסֶפֶת", "שָׁוִין.", "הֵיךְ", "עֲבִידָא.", "הֲוָה", "יְלִיף", "תְּרִים", "חַד", "מִן", "חַמְשִׁין", "כַּד", "הוּא", "תְּרִים", "חַד", "מִן", "אַרְבָּעִין", "מַפְסִיד", "לֵיהּ", "שִׁיתָא", "רוֹבְעִין.", "כַּד", "הוּא", "תְּרִים", "חַד", "מִן", "שִׁיתִין", "מִתְגַּר", "לֵיהּ", "אַרְבָּעָה", "רוֹבְעִין."]

def words : List String := paragraph2 ++ paragraph3
abbrev authorized (told knows : Bool) := told || knows

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abbin-b-cahana» then decide ((words.drop 46).take 3 = ["בּוּן", "בַּר", "כַּהֲנָא"]) else
  false

theorem textualCase (t k : Bool) :
    (inPassage «rebbi-abbin-b-cahana» = true ∧
     (words.drop 33).take 11 = ["הָא", "יוֹדֵעַ", "אַף", "עַל", "פִּי", "שֶׁלֹּא", "אָמַר", "לוֹ", "כְּמִי", "שֶׁאָמַר", "לוֹ."]) ∧
    (authorized t k = true ↔ t = true ∨ k = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases k <;> decide

theorem consequence (t : Nat) :
    (inPassage «rebbi-abbin-b-cahana» = true ∧
     (words.drop 78).take 4 = ["מַפְסִיד", "לֵיהּ", "שִׁיתָא", "רוֹבְעִין."] ∧
     (words.drop 88).take 4 = ["מִתְגַּר", "לֵיהּ", "אַרְבָּעָה", "רוֹבְעִין."]) ∧
    (t = 1200 → t / 40 - t / 50 = 6 ∧ t / 50 - t / 60 = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TerumaTenthMoreOrLess
