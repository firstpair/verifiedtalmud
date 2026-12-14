import VerifiedTalmud.Catalog
/-! 5:5:1–2. The flags record the prayer and its fluency in his mouth. Rav Aḥa bar Yaakov limits it to the first blessing, Avot. -/
namespace Talmud.FluentPrayerSign
open Catalog

def paragraph1 : List String := ["משנה:", "הַמִּתְפַּלֵּל", "וְטָעָה", "סִימָן", "רַע", "לוֹ.", "וְאִם", "שְׁלִיחַ", "צִיבּוּר", "הוּא", "סִימָן", "רַע", "לְשׁוֹלְחָיו", "שֶׁשְּׁלוּחוֹ", "שֶׁל", "אָדָם", "כְּמוֹתוֹ.", "אָ‍מְרוּ", "עָלָיו", "עַל", "רִבִּי", "חֲנִינָא", "בֶּן", "דוֹסָא", "שֶׁהָיָה", "מִתְפַּלֵּל", "עַל", "הַחוֹלִים", "וְאוֹמֵר", "זֶה", "חַי", "וְזֶה", "מֵת.", "אָ‍מְרוּ", "לוֹ", "מְנַיִין", "אַתָּה", "יוֹדֵעַ.", "אָמַר", "לָהֶן", "אִם", "שְׁגוּרָה", "תְפִילָּתִי", "בְּפִי", "יוֹדֵעַ", "אֲנִי", "שֶׁהוּא", "מְקוּבָּל.", "וְאִם", "לָאו", "יוֹדֵעַ", "אֲנִי", "שֶׁהוּא", "מְטוּרָף."]
def paragraph2 : List String := ["הלכה:", "רַב", "אַחָא", "בַּר", "יַעֲקֹב", "אָמַר", "וּבִלְבַד", "בְּאָבוֹת."]

def words : List String := paragraph1 ++ paragraph2
abbrev accepted (prayed fluent : Bool) := prayed && fluent
abbrev badSign (errs inAvot : Bool) := errs && inAvot

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-dosa» then decide ((words.drop 20).take 4 = ["רִבִּי", "חֲנִינָא", "בֶּן", "דוֹסָא"]) else
  if p = «rav-aha-b-yaakov» then decide ((words.drop 55).take 4 = ["רַב", "אַחָא", "בַּר", "יַעֲקֹב"]) else
  false

theorem textualCase (p f : Bool) :
    (inPassage «rabbi-chanina-b-dosa» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 40).take 8 = ["אִם", "שְׁגוּרָה", "תְפִילָּתִי", "בְּפִי", "יוֹדֵעַ", "אֲנִי", "שֶׁהוּא", "מְקוּבָּל."]) ∧
    (accepted p f = true ↔ p = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases f <;> decide

theorem consequence (e a : Bool) :
    (inPassage «rabbi-chanina-b-dosa» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 60).take 2 = ["וּבִלְבַד", "בְּאָבוֹת."]) ∧
    (badSign e a = true ↔ e = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases a <;> decide

end Talmud.FluentPrayerSign
