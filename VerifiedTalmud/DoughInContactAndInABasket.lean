import VerifiedTalmud.Catalog
/-! 2:2:1. For quantities sufficient when combined, Rabbi Eliezer’s additional rule makes a difference exactly when the portions are gathered in a basket without adhering. Both tests leave the portions separate exactly when there is neither adhesion nor collection in the basket. -/
namespace Talmud.DoughInContactAndInABasket
open Catalog

def words : List String := ["משנה:", "מִי", "שֶׁאֵינוֹ", "יָכוֹל", "לַעֲשׂוֹת", "עִיסָּתוֹ", "בְטָהֳרָה", "יַעֲשֶׂנָּה", "קַבִּין", "וְאַל", "יַעֲשֶׂנָּה", "בְטוּמְאָה.", "רִבִּי", "עֲקִיבָה", "אוֹמֵר", "יַעֲשֶׂנָּה", "בְטוּמְאָה", "וְאַל", "יַעֲשֶׂנָּה", "קַבִּין", "שֶׁכְּשֵׁם", "שֶׁהוּא", "קוֹרֵא", "לַטְּהוֹרָה", "כָּךְ", "הוּא", "קוֹרֵא", "לַטְּמֵיאָה.", "לְזוֹ", "קוֹרֵא", "חַלָּה", "בְשֵׁם", "וּלְזוֹ", "קוֹרֵא", "חַלָּה", "בְשֵׁם.", "אֲבָל", "קַבִּים", "אֵין", "לָהֶן", "חַלָּה", "בְשֵׁם.", "הָעוֹשֶׂה", "עִיסָּתוֹ", "קַבִּין", "וְנָגְעוּ", "זֶה", "בַזֶּה", "פְּטוּרִין", "מִן", "הַחַלָּה", "עַד", "שֶׁיִּשּׁוֹכוּ.", "רִבִּי", "אֱלִיעֶזֶר", "אוֹמֵר", "אַף", "הָרוֹדֶה", "וְנוֹתֵן", "לַסָּל", "הַסָּל", "מְצָרְפָן."]

def contactRule (adhering : Bool) := adhering
def basketRule (adhering basket : Bool) := adhering || basket

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 53).take 2 = ["רִבִּי", "אֱלִיעֶזֶר"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 45).take 8 = ["וְנָגְעוּ", "זֶה", "בַזֶּה", "פְּטוּרִין", "מִן", "הַחַלָּה", "עַד", "שֶׁיִּשּׁוֹכוּ."] ∧
     (words.drop 53).take 9 = ["רִבִּי", "אֱלִיעֶזֶר", "אוֹמֵר", "אַף", "הָרוֹדֶה", "וְנוֹתֵן", "לַסָּל", "הַסָּל", "מְצָרְפָן."]) ∧
    (contactRule a ≠ basketRule a b ↔ a = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 48).take 5 = ["פְּטוּרִין", "מִן", "הַחַלָּה", "עַד", "שֶׁיִּשּׁוֹכוּ."] ∧
     (words.drop 56).take 6 = ["אַף", "הָרוֹדֶה", "וְנוֹתֵן", "לַסָּל", "הַסָּל", "מְצָרְפָן."]) ∧
    ((contactRule a = false ∧ basketRule a b = false) ↔ a = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.DoughInContactAndInABasket
