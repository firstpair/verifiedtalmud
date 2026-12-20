import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 4:9:1. Use the prior conditional refusal as decisive for service even in the alternative attire. The test concerns these two refusals alone. Use Yose ben Bevai’s reported tradition from Moses at Sinai. Compare including or omitting the bracketed requirement of black. A change is possible only for a square form. Other requirements are outside this test. -/
namespace Talmud.PreconditionsForLeadingPrayer
open Catalog

def words : List String := ["משנה:", "הָאוֹמֵר", "אֵינִי", "עוֹבֵר", "לִפְנֵי", "הַתֵּיבָה", "בִּצְבוּעִין", "אַף", "בִּלְבָנִים", "לֹא", "יַעֲבוֹר.", "בְּסַנְדָּל", "אֵינִי", "עוֹבֵר", "אַף", "יָחֵף", "לֹא", "יַעֲבוֹר.", "הָעוֹשֶׂה", "תְּפִילָּתוֹ", "עֲגוּלָּה", "סַכָּנָה", "וְאֵין", "בָּהּ", "מִצְוָה.", "נְתָנָהּ", "עַל", "מִצְחוֹ", "אוֹ", "עַל", "פַּס", "יָדוֹ", "הֲרֵי", "זוֹ", "דֶּרֶךְ", "הַמִּינוּת.", "צִיפָּהּ", "זָהָב", "וּנְתָנָהּ", "עַל", "בֵית", "אוּנְקְלִי", "שֶׁלּוֹ", "הֲרֵי", "זוֹ", "דֶּרֶךְ", "הַחִיצוֹנִין:"]
def context4s9p2 : List String := ["הלכה:", "תַּנָּה", "רִבִּי", "יוֹסֵי", "בֶּן", "בֵּבַי.", "תַּפִילִּין", "מְרוּבָּעוֹת", "[שְׁחוֹרוֹת]", "הֲלָכָה", "לְמֹשֶׁה", "מִסִּינַי."]


def disqualified (color footwear : Bool) := color || footwear
def form (square black readBracket : Bool) := square && (!readBracket || black)

def inPassage (p : Person) : Bool :=
  if p = «yose-ben-bevai» then decide ((context4s9p2.drop 2).take 4 = ["רִבִּי", "יוֹסֵי", "בֶּן", "בֵּבַי."]) else
  if p = «moses» then decide ((context4s9p2.drop 10).take 2 = ["לְמֹשֶׁה", "מִסִּינַי."]) else
  false

theorem twoRefusals (c f : Bool) :
    ((words.drop 2).take 9 = ["אֵינִי", "עוֹבֵר", "לִפְנֵי", "הַתֵּיבָה", "בִּצְבוּעִין", "אַף", "בִּלְבָנִים", "לֹא", "יַעֲבוֹר."] ∧
     (words.drop 11).take 7 = ["בְּסַנְדָּל", "אֵינִי", "עוֹבֵר", "אַף", "יָחֵף", "לֹא", "יַעֲבוֹר."]) ∧
    (disqualified c f = disqualified f c ∧ (disqualified c f = false ↔ c = false ∧ f = false)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases f <;> decide

theorem bracketedWord (s b : Bool) :
    (inPassage «yose-ben-bevai» = true ∧
     inPassage «moses» = true ∧
     (context4s9p2.drop 6).take 3 = ["תַּפִילִּין", "מְרוּבָּעוֹת", "[שְׁחוֹרוֹת]"] ∧
     (words.drop 18).take 7 = ["הָעוֹשֶׂה", "תְּפִילָּתוֹ", "עֲגוּלָּה", "סַכָּנָה", "וְאֵין", "בָּהּ", "מִצְוָה."]) ∧
    ((form s b true ≠ form s b false ↔ s = true ∧ b = false) ∧ form false b s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

end Talmud.PreconditionsForLeadingPrayer
