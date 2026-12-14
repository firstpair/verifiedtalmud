import VerifiedTalmud.Catalog
/-! 7:6:2–3. A true flag records that the basket lies between the two parties. The Hebrew of the next clause is terse, and only this condition is modeled. Rabbi Ḥanina, who opens the paragraph, is not named because several sages bear the name. The passage contrasts a lodger with a townsman, whose practice is to pay first. -/
namespace Talmud.BasketBetweenShopkeeperAndBuyer
open Catalog

def paragraph2 : List String := ["הלכה:", "אָמַר", "לַחֶנְוָונִי", "תֶּן", "לִי", "בְדֵינָר", "פֵּירוֹת", "כול׳.", "רִבִּי", "חֲנִינָא", "אָמַר.", "בְּמַחֲלוֹקֶת.", "אָמַר", "רִבִּי", "יוּדָה.", "אֵימָתַי.", "בִּזְמַן", "שֶׁהָיְתָה", "הַקּוּפָּה", "מוּנַחַת", "בֵּין", "שְׁנֵיהֶן.", "אֲבָל", "אִם", "הָיְתָה", "יוֹצְאָה", "מִתַּחַת", "יְדֵי", "אֶחָד", "מֵהֶן."]
def paragraph3 : List String := ["עוֹד", "הִיא", "בַמַּחֲלוֹקֶת.", "הָדָא", "דַּתָּ", "מַר", "בָּאַכְסְנַאי.", "אֲבָל", "בְּבֶן", "עִיר", "דַּרְכּוֹ", "לִיתֵּן", "אִיסָּר", "עַד", "שֶׁלֹּא", "יִטּוֹל", "דֵּינָרוֹ."]

def words : List String := paragraph2 ++ paragraph3
abbrev disputed (between : Bool) := between
abbrev paysFirst (townsman : Bool) := townsman

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 13).take 2 = ["רִבִּי", "יוּדָה."]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 16).take 6 = ["בִּזְמַן", "שֶׁהָיְתָה", "הַקּוּפָּה", "מוּנַחַת", "בֵּין", "שְׁנֵיהֶן."]) ∧
    (disputed b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 37).take 10 = ["אֲבָל", "בְּבֶן", "עִיר", "דַּרְכּוֹ", "לִיתֵּן", "אִיסָּר", "עַד", "שֶׁלֹּא", "יִטּוֹל", "דֵּינָרוֹ."]) ∧
    (paysFirst t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.BasketBetweenShopkeeperAndBuyer
