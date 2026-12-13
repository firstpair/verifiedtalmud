import VerifiedTalmud.Catalog
/-! 1:1:10. Rabbi Ila restricts the other-town permission to contract work. Against the expansive reading of Rabbi Shimon ben Elazar, only work outside that arrangement yields disagreement. Changing whether the work is attached to the ground never distinguishes the two interpretations within the other town. Both depend at most on the employment arrangement. -/
namespace Talmud.PieceworkInAnotherTown
open Catalog

def words : List String := ["אוּמָנִים", "יִשְׂרָאֵל", "שֶׁהָיוּ", "עוֹשִׂין", "עִם", "הַגּוֹי", "בָּאִידָן", "בְּתוֹךְ", "בֵּיתוֹ", "אָסוּר.", "בְּתוֹךְ", "בָּתֵּיהֶן", "מוּתָּר.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "אֶלְעָזָר", "אוֹמֵר.", "בַּמֶּה", "דְּבָרִים", "אֲמוּרִים.", "בְּתָלושׁ", "מִן", "הַקַּרְקַע.", "אֲבָל", "בִּמְחוּבָּר", "לַקַּרְקַע", "אָסוּר.", "בְּעִיר", "אֲחֶרֶת", "בֵּין", "כָּךְ", "וּבֵין", "כָּךְ", "מוּתָּר.", "מָהוּ", "בֵּין", "כָּךְ", "וּבֵין", "כָּךְ", "מוּתָּר.", "בֵּין", "בְּתָלוּשׁ", "בֵּין", "בִּמְחוּבָּר", "בֵּין", "בְּשָׂכִיר", "בֵּין", "בְּקִיבּוֹלֶת.", "אָמַר", "רִבִּי", "לָא.", "בֵּין", "בְּתָלוּשׁ", "בֵּין", "בִּמְחוּבָּר", "וּבִלְבַד", "בְּקִיבּוֹלֶת.", "רִבִּי", "שִׁמְעוֹן", "בַּר", "כַּרְסָנָה", "בְשֵׁם", "רִבִּי", "אָחָא.", "בְּשַׁבָּת", "וּבְאֵבֶל", "וּבַעֲבוֹדָה", "זָרָה", "הֲלָכָה", "כְרִבִּי", "שִׁמְעוֹן", "בֶּן", "אֶלְעָזָר."]

def allowedThere (ila fixed piece : Bool) := if ila then piece else fixed || !fixed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 13).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "אֶלְעָזָר"]) else
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 50).take 2 = ["רִבִּי", "לָא."]) else
  false

theorem textualCase (f p : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 28).take 7 = ["בְּעִיר", "אֲחֶרֶת", "בֵּין", "כָּךְ", "וּבֵין", "כָּךְ", "מוּתָּר."] ∧
     (words.drop 52).take 6 = ["בֵּין", "בְּתָלוּשׁ", "בֵּין", "בִּמְחוּבָּר", "וּבִלְבַד", "בְּקִיבּוֹלֶת."]) ∧
    (allowedThere true f p ≠ allowedThere false f p ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases p <;> decide

theorem consequence (i p : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 41).take 8 = ["בֵּין", "בְּתָלוּשׁ", "בֵּין", "בִּמְחוּבָּר", "בֵּין", "בְּשָׂכִיר", "בֵּין", "בְּקִיבּוֹלֶת."] ∧
     (words.drop 52).take 6 = ["בֵּין", "בְּתָלוּשׁ", "בֵּין", "בִּמְחוּבָּר", "וּבִלְבַד", "בְּקִיבּוֹלֶת."]) ∧
    (allowedThere i true p = allowedThere i false p) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases p <;> decide

end Talmud.PieceworkInAnotherTown
