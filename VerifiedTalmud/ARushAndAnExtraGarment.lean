import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 10:13:2. Restrict the material choice to the two alternatives in the report. Record the objection of excess clothing separately from the later discussion of interposition. Test a sash used as a bandage against the two proposed criteria. Keep open whether the name alone disqualifies. -/
namespace Talmud.ARushAndAnExtraGarment
open Catalog

def words : List String := ["הלכה:", "פיס׳.", "יְהוּדָה", "בִּרְבִּי", "אָמַר.", "לֹא", "שָׁנוּ", "אֶלָּא", "גָמִי", "אֲבָל", "בינגיון", "אָסוּר", "מִפְּנֵי", "יִתּוּר", "בְּגָדִים.", "סָבְרִין", "מֵמַר.", "יִתּוּר", "בְּגָדִים", "כְּחִיסּוּר", "בְּגָדִים.", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "בְשֵׁם", "רִבִּי", "יָסָא.", "דְּרִבִּי", "חֲנִינָא.", "דְּאַמַר", "רִבִּי", "חֲנִינָא.", "בִּלְבַד", "שֶׁלֹּא", "יָחוּץ", "בֵּינוֹ", "לְבֵין", "בֶּגֶד", "וְלֹא", "בֵין", "בֶּגֶד", "לְבֶגֶד.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "חֲנִינָה.", "אֵי", "זֶהוּ", "יִיתּוּר", "בְּגָדִים.", "שְׁתֵּי", "כָּתְנוֹת", "שְׁתֵּי", "מִצְנָפוֹת", "שְׁנֵי", "מִכְנָסַיִם", "שְׁנֵי", "אַבְנֵטִים.", "כֹּהֵן", "שֶׁלָּקָה", "בְּאֶצְבָּעוֹ", "וְכָרַךְ", "עָלֶיהָ", "אַבְנֵט.", "כָּל", "שֵׁם", "אַבְנֵט", "פֹּסֵול", "אוֹ", "אֵינוֹ", "פֹסֵול", "אֶלָּא", "מַלְבּוּשׁ."]


def extra (rush : Bool) := !rush
def invalid (byName calledSash worn : Bool) := calledSash && (byName || worn)

def inPassage (p : Person) : Bool :=
  if p = «yehuda-berabbi-rush» then decide ((words.drop 2).take 3 = ["יְהוּדָה", "בִּרְבִּי", "אָמַר."]) else
  false

theorem statedLimit (r : Bool) :
    (inPassage «yehuda-berabbi-rush» = true ∧
     (words.drop 2).take 13 = ["יְהוּדָה", "בִּרְבִּי", "אָמַר.", "לֹא", "שָׁנוּ", "אֶלָּא", "גָמִי", "אֲבָל", "בינגיון", "אָסוּר", "מִפְּנֵי", "יִתּוּר", "בְּגָדִים."]) ∧
    (extra r ≠ extra (!r) ∧ extra false = true ∧ extra true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem aSashOnTheFinger (s w : Bool) :
    ((words.drop 59).take 15 = ["כֹּהֵן", "שֶׁלָּקָה", "בְּאֶצְבָּעוֹ", "וְכָרַךְ", "עָלֶיהָ", "אַבְנֵט.", "כָּל", "שֵׁם", "אַבְנֵט", "פֹּסֵול", "אוֹ", "אֵינוֹ", "פֹסֵול", "אֶלָּא", "מַלְבּוּשׁ."]) ∧
    (invalid true s w ≠ invalid false s w ↔ s = true ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases w <;> decide

end Talmud.ARushAndAnExtraGarment
