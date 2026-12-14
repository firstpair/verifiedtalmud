import VerifiedTalmud.Catalog
/-! 4:6:7–8. The first flag marks something like wood, the second that Sabbatical holiness rests on it. Wood may be cooked, but because Sabbatical holiness falls on these they may not be. The first flag marks grapes that contain fluid, the second that they are eaten at that stage. Rebbi Abun: at that stage they are commonly eaten, so the Sabbatical rules apply then. -/
namespace Talmud.PithLikeWoodOwlsEatUnripe
open Catalog

def paragraph7 : List String := ["מֵאֵימָתַי", "אוֹכְלִין", "פֵּירוֹת", "כו׳.", "קוּר", "וכִפָּנִיּוֹת", "הֲרֵי", "הֵן", "כְּעֵץ", "וְכֵן", "אָנוּ", "אוֹמְרִים", "וְעֵץ", "אָסוּר", "לְשׁוֹלְקוֹ", "אֶלָּא", "בְּגִין", "דִּקְדוּשַׁת", "שְׁבִיעִית", "חָלָה", "עָלָיו", "לְפוּם", "כֵּן", "צָרַךְ", "מֵימַר", "אָסוּר."]
def paragraph8 : List String := ["הַבּוֹסֶר", "מִשֶּׁהֵבִיא", "מַיִם", "כו׳.", "גַּבֵּי", "בּוֹסֵר", "מַה", "אִית", "לָךְ", "אָמַר.", "אָמַר", "רִבִּי", "אָבוּן", "שֶׁכֵּן", "דֶּרֶךְ", "הַקִּיהוֹת", "אוֹכְלוֹת", "אוֹתוֹ."]

def words : List String := paragraph7 ++ paragraph8
abbrev mayCook (woodlike sabbaticalHoly : Bool) := woodlike && !sabbaticalHoly
abbrev holyFromStage (hasFluid eatenThen : Bool) := hasFluid && eatenThen

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abun-jerusalem» then decide ((words.drop 36).take 4 = ["אָמַר", "רִבִּי", "אָבוּן", "שֶׁכֵּן"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-abun-jerusalem» = true ∧
     (words.drop 4).take 5 = ["קוּר", "וכִפָּנִיּוֹת", "הֲרֵי", "הֵן", "כְּעֵץ"]) ∧
    (mayCook true true = false ∧ mayCook true false = true ∧ mayCook false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-abun-jerusalem» = true ∧
     (words.drop 39).take 5 = ["שֶׁכֵּן", "דֶּרֶךְ", "הַקִּיהוֹת", "אוֹכְלוֹת", "אוֹתוֹ."]) ∧
    (holyFromStage true true = true ∧ holyFromStage false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.PithLikeWoodOwlsEatUnripe
