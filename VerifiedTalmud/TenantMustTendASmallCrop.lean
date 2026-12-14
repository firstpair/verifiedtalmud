import VerifiedTalmud.Catalog
/-! 9:4:1. The flags mark a crop enough for a pile, a crop enough to replace the seed, and Rebbi Jehudah’s view. He asks what fixed size a pile has and requires only enough for the seed that was sown. -/
namespace Talmud.TenantMustTendASmallCrop
open Catalog

def words : List String := ["משנה:", "הַמְקַבֵּל", "שָׂדֶה", "מֵחֲבֵירוֹ", "וְלֹא", "רָצָה", "לְנַכֵּשׁ", "וְאָמַר", "לוֹ", "מָה", "אִיכְפַּת", "לָךְ", "הוֹאִיל", "וַאֲנִי", "נוֹתֵן", "לָךְ", "חֲכוֹרָךְ", "אֵין", "שׁוֹמְעִין", "לוֹ", "מִפְּנֵי", "שֶׁיָּכוֹל", "לוֹמַר", "לוֹ", "לְמָחָר", "אַתְּ", "יוֹצֵא", "מִמֶּנָּה", "וְהִיא", "מַעֲלָה", "לְפָנַיי", "עֲשָׂבִים.", "הַמְקַבֵּל", "שָׂדֶה", "מֵחֲבֵירוֹ", "וְלֹא", "עָשָׂת.", "אִם", "יֵשׁ", "בָּהּ", "כְּדֵי", "לְהַעֲמִיד", "כְּרִי", "חַיָיב", "לְטַפֵּל", "בָּהּ.", "אָמַר", "רִבִּי", "יְהוּדָה", "מַה", "קִיצְבָּה", "בַּכְּרִי.", "אֶלָּא", "אִם", "יֵשׁ", "בָּהּ", "כְּדֵי", "נְפִילָה."]

abbrev mustTend (enoughForPile enoughForSeed yehudaView : Bool) : Bool := if yehudaView then enoughForSeed else enoughForPile

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 48).take 1 = ["יְהוּדָה"]) else
  false

theorem textualCase (p s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 37).take 8 = ["אִם", "יֵשׁ", "בָּהּ", "כְּדֵי", "לְהַעֲמִיד", "כְּרִי", "חַיָיב", "לְטַפֵּל"]) ∧
    (mustTend p s false = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> decide

theorem consequence (p s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 46).take 5 = ["אָמַר", "רִבִּי", "יְהוּדָה", "מַה", "קִיצְבָּה"]) ∧
    (mustTend p s true = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> decide

end Talmud.TenantMustTendASmallCrop
