import VerifiedTalmud.Catalog
/-! 3:5:1. Use a finite domain for the seven deferred changes and the final hypothetical birth. The negative finding concerns this declaration alone. None marks the last formula that nothing was said. It differs from an express negative ruling but neither yields an effective betrothal. -/
namespace Talmud.DeferredChangesAndTheUnbornDaughter
open Catalog

def words : List String := ["משנה:", "הָאוֹמֵר", "לָאִשָּׁה", "הֲרֵי", "אַתְּ", "מְקוּדֶּשֶׁת", "לִי", "לְאַחַר", "שֶׁאֶתְגַּיֵיר", "אוֹ", "לְאַחַר", "שְׁתִּתְגַּיְירִי", "לְאַחַר", "שֶׁאֶשְׁתַּחְרֵר", "אוֹ", "לְאַחַר", "שֶׁתִּשְׁתַּחְרְרִי", "לְאַחַר", "שֶׁיָּמוּת", "בַּעֲלֵיךְ", "אוֹ", "לְאַחַר", "שֶׁתָּמוּת", "אֲחוֹתֵיךְ", "לְאַחַר", "שֶׁיַּחֲלוֹץ", "לֵיךְ", "יְבָמֵיךְ", "אֵינָהּ", "מְקוּדֶּשֶׁת.", "וְכֵן", "הָאוֹמֵר", "לַחֲבֵירוֹ", "אִם", "יָלְדָה", "אִשְׁתְּךָ", "נְקֵיבָה", "הֲרֵי", "הִיא", "מְקוּדֶּשֶׁת", "לִי", "לֹא", "אָמַר", "כְּלוּם."]

inductive Future1087 where
  | hisConversion | herConversion | hisFreedom | herFreedom | husbandDeath | sisterDeath | release | daughter
  deriving DecidableEq
open Future1087
def ruling1087 : Future1087 → Option Bool
  | daughter => none
  | _ => some false

theorem textualCase (f : Future1087) :
    ((words.drop 7).take 23 = ["לְאַחַר", "שֶׁאֶתְגַּיֵיר", "אוֹ", "לְאַחַר", "שְׁתִּתְגַּיְירִי", "לְאַחַר", "שֶׁאֶשְׁתַּחְרֵר", "אוֹ", "לְאַחַר", "שֶׁתִּשְׁתַּחְרְרִי", "לְאַחַר", "שֶׁיָּמוּת", "בַּעֲלֵיךְ", "אוֹ", "לְאַחַר", "שֶׁתָּמוּת", "אֲחוֹתֵיךְ", "לְאַחַר", "שֶׁיַּחֲלוֹץ", "לֵיךְ", "יְבָמֵיךְ", "אֵינָהּ", "מְקוּדֶּשֶׁת."]) ∧
    (ruling1087 f = some false ↔ f ≠ daughter) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Future1087) :
    ((words.drop 30).take 14 = ["וְכֵן", "הָאוֹמֵר", "לַחֲבֵירוֹ", "אִם", "יָלְדָה", "אִשְׁתְּךָ", "נְקֵיבָה", "הֲרֵי", "הִיא", "מְקוּדֶּשֶׁת", "לִי", "לֹא", "אָמַר", "כְּלוּם."]) ∧
    (ruling1087 daughter = none ∧ ruling1087 f ≠ some true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.DeferredChangesAndTheUnbornDaughter
