import VerifiedTalmud.Catalog
/-! 9:1:3–4. The fiber flag indicates wool or linen. This checks only eligibility by fiber and whiteness, with the other requirements held fixed. Compare the two criteria at both possible values of whiteness. The conclusion is limited to the fiber and color tests. -/
namespace Talmud.JonahTextileColor
open Catalog

def paragraph3 : List String := ["אֵין", "מִיטָּמֵא", "בִּנְגָעִים", "אֶלָּא", "צֶמֶר", "וּפִשְׁתִּים.", "דִּכְתִיב", "בְּבֶגֶד", "צֶמֶר", "אוֹ", "בְּבֶגֶד", "פִּשְׁתִּים.", "יָכוֹל", "יְהוּ", "מִטָּמְאִין", "בֵּין", "צְבוּעִין", "בֵּין", "שֶׁאֵינָן", "צְבוּעִין", "תַּלְמוּד", "לוֹמַר", "בֶּגֶד", "צֶמֶר", "אוֹ", "בֶּגֶד", "פִּשְׁתִּים.", "מָה", "פִּשְׁתִּים", "כִּבְרִיָיתָהּ", "אַף", "צֶמֶר", "כִּבְרִיָיתוֹ.", "אוֹצִיא", "אֶת", "הַצָּבוּעַ", "בִּידֵי", "אָדָם", "וְלֹא", "אוֹצִיא", "אֶת", "הַצָּבוּעַ", "בִּידֵי", "שָׁמַיִם", "תַּלְמוּד", "לוֹמַר", "לַפִּשְׁתִּים", "וְלַצָּמֶר", "מַה", "פִּשְׁתִּים", "לְבָנָה", "אַף", "צֶמֶר", "לָבָן."]
def paragraph4 : List String := ["תַּנִּינָן", "תְּרֵין", "כְּלָלִין", "וְלָא", "דָמְיָין", "דֵּין", "לְדֵין.", "תַּנִּינָן", "אֵין", "אָסוּר", "מִשּׁוּם", "כִּלְאַיִם", "אֶלָּא", "צֶמֶר", "וּפִשְׁתִּים", "בֵּין", "צְבוּעִין", "בֵּין", "לְבָנִין.", "תַּנִּינָן", "אֵין", "מִטָּמֵא", "בִּנְגָעִים", "אֶלָּא", "צֶמֶר", "וּפִשְׁתִּים", "וּבִלְבַד", "לְבָנִים.", "רִבִּי", "יוֹנָה", "בּוֹצְרַיָיה", "בָּעָא", "קוֹמֵי", "רִבִּי", "מָנָא", "תַּמָּן", "אַתְּ", "אָמַר", "בֵּין", "צְבוּעִין", "בֵּין", "לְבָנִים", "וְהָכָא", "אַתְּ", "אָמַר", "וּבִלְבַד", "לְבָנִים.", "אָמַר", "לֵיהּ", "שַׁנְיָיא", "הִיא", "שֶׁשָּׁנָה", "עָלָיו", "הַכָּתוּב", "צֶמֶר", "צֶמֶר", "שְׁנֵי", "פְעָמִים", "מָה", "פִּשְׁתָּן", "כִּבְרִיָיתָהּ", "אַף", "צֶמֶר", "כִּבְרִיָיתוֹ."]

def words : List String := paragraph3 ++ paragraph4
abbrev mixtureMaterial (fiber _white : Bool) := fiber = true
abbrev lesionMaterial (fiber white : Bool) := fiber = true ∧ white = true

def inPassage (p : Person) : Bool :=
  if p = «rebbi-jonah-from-bostra» then decide ((words.drop 84).take 1 = ["בּוֹצְרַיָיה"]) else
  false

theorem textualCase (fiber white : Bool) :
    (inPassage «rebbi-jonah-from-bostra» = true ∧
     (words.drop 82).take 3 = ["רִבִּי", "יוֹנָה", "בּוֹצְרַיָיה"] ∧
     (words.drop 92).take 4 = ["בֵּין", "צְבוּעִין", "בֵּין", "לְבָנִים"] ∧
     (words.drop 80).take 2 = ["וּבִלְבַד", "לְבָנִים."]) ∧
    ((mixtureMaterial fiber white ∧ ¬ lesionMaterial fiber white) ↔ fiber = true ∧ white = false) := by
  refine ⟨by decide, ?_⟩
  cases fiber <;> cases white <;> decide

theorem consequence (fiber : Bool) :
    (inPassage «rebbi-jonah-from-bostra» = true ∧
     (words.drop 48).take 6 = ["מַה", "פִּשְׁתִּים", "לְבָנָה", "אַף", "צֶמֶר", "לָבָן."] ∧
     (words.drop 112).take 6 = ["מָה", "פִּשְׁתָּן", "כִּבְרִיָיתָהּ", "אַף", "צֶמֶר", "כִּבְרִיָיתוֹ."]) ∧
    ((∀ w : Bool, mixtureMaterial fiber w ↔ lesionMaterial fiber w) ↔ fiber = false) := by
  refine ⟨by decide, ?_⟩
  cases fiber <;> decide

end Talmud.JonahTextileColor
