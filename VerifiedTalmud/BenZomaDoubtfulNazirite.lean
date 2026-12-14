import VerifiedTalmud.Catalog
/-! 8:2:8–9. If he was impure the bird sin offering is the obligation; if pure, the burnt offering. Exactly one is obligatory. Let e be the years before eating sacrifices and w the years before wine and corpse impurity. -/
namespace Talmud.BenZomaDoubtfulNazirite
open Catalog

def paragraph8 : List String := ["כֵּיצַד", "עוֹשִׂין", "לוֹ", "כְּדִבְרֵי", "בֶּן", "זוֹמָא.", "הֲרֵי", "זֶה", "מֵבִיא", "עוֹלַת", "בְּהֵמָה", "וּמְגַלֵּחַ", "עָלֶיהָ", "חַטָּאת", "הָעוֹף", "וּמַתְנֶה", "עָלֶיהָ", "וְאוֹמֵר.", "אִם", "טָמֵא", "הָיִיתִי", "הַחַטָּאת", "מֵחוֹבָתִי", "וְהָעוֹלָה", "נְדָבָה.", "אִם", "טָהוֹר", "הָיִיתִי", "הָעוֹלָה", "מֵחוֹבָתִי", "וְחַטָּאת", "סָפֵק.", "מְגַלֵּחַ", "עָלֵיהָ", "רֹאשׁוֹ", "וּזְקָנוֹ", "וְגַבּוֹת", "עֵינָיו", "כול׳."]
def paragraph9 : List String := ["שׁוֹתֶה", "יַיִן", "וּמִיטַּמֵּא", "לַמֵּתִים", "מִיַּד.", "בַּמֶּה", "דְבָרִים", "אֲמוּרִים.", "בִּזְמַן", "שֶׁנָּזַר", "מִתּוֹךְ", "יְמֵי", "נְזִירוּתוֹ.", "אֲבָל", "אִם", "נָזַר", "מִתּוֹךְ", "יְמֵי", "צָרְעָתוֹ", "אוֹכֵל", "בַּקֳּדָשִׁים", "אֲפִילוּ", "לְאַחַר", "שְׁתֵּי", "שָׁנִים.", "שׁוֹתֶה", "בַּיַּיִן", "וּמִיטַּמֵּא", "אַחַר", "ד̇", "שָׁנִים."]

def words : List String := paragraph8 ++ paragraph9
abbrev sinOfferingDue (impure : Bool) := impure
abbrev burntOfferingDue (impure : Bool) := !impure

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-zoma» then decide ((words.drop 3).take 3 = ["כְּדִבְרֵי", "בֶּן", "זוֹמָא."]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «shimon-b-zoma» = true ∧
     (words.drop 18).take 6 = ["אִם", "טָמֵא", "הָיִיתִי", "הַחַטָּאת", "מֵחוֹבָתִי", "וְהָעוֹלָה"]) ∧
    (sinOfferingDue i = !burntOfferingDue i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (e w : Nat) :
    (inPassage «shimon-b-zoma» = true ∧
     (words.drop 58).take 5 = ["אוֹכֵל", "בַּקֳּדָשִׁים", "אֲפִילוּ", "לְאַחַר", "שְׁתֵּי"]) ∧
    (e = 2 → w = 4 → w = 2 * e) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BenZomaDoubtfulNazirite
