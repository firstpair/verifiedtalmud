import VerifiedTalmud.Catalog
/-! 9:2:23. The flags mark rain from above and the earth opening to it. As with male and female, the earth bears fruit only when rain falls and it opens to receive it. Because it fertilizes the earth. Rebbi Aḥa, who taught this in the name of Rebbi Simeon ben Gamliel, is left unnamed: the catalog’s rav-aha mixes the Babylonian Rav Aḥa with this Amora, and which Simeon ben Gamliel is meant is not settled. -/
namespace Talmud.UpperWatersAndTheEarth
open Catalog

def words : List String := ["וְאָמַר", "רִבִּי", "לֵוִי", "הַמַּיִם", "הָעֶלְיוֹנִים", "זְכָרִים", "וְתַחְתּוֹנִים", "נְקֵבוֹת.", "מַה", "טַעַם", "תִּפְתַּח", "אֶרֶץ.", "כִּנְקֵבָה", "הַזֹּאת", "שֶׁהִיא", "פוֹתַחַת", "לִפְנֵי", "הַזָּכָר.", "וְיִפְרוּ", "יֶשַׁע.", "זוּ", "פִּרְיָה", "וְרִבְיָיה.", "וּצְדָקָה", "תַצְמִיחַ", "יַחַד.", "זוּ", "יְרִידַת", "הַגְּשָׁמִים.", "כִּי", "אֲנִי", "יי", "בְּרָאתִיו.", "לְכַךְ", "בְּרָאתִיהָ", "לְתִיקוּנוֹ", "וּלְיִישּׁוּבוֹ", "שֶׁל", "עוֹלָם.", "רִבִּי", "אָחָא", "תַנִּי", "לָהּ", "בְּשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "וְלָמָּה", "נִקְרָא", "שְׁמָהּ", "רְבִיעָה", "שֶׁהִיא", "רוֹבַעַת", "אֶת", "הָאָרֶץ."]

abbrev fruitful (upperFalls earthOpens : Bool) : Bool := upperFalls && earthOpens

def inPassage (p : Person) : Bool :=
  if p = «rabbi-levi» then decide ((words.drop 1).take 2 = ["רִבִּי", "לֵוִי"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-levi» = true ∧
     (words.drop 3).take 4 = ["הַמַּיִם", "הָעֶלְיוֹנִים", "זְכָרִים", "וְתַחְתּוֹנִים"]) ∧
    (fruitful true e = e ∧ fruitful false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-levi» = true ∧
     (words.drop 48).take 7 = ["וְלָמָּה", "נִקְרָא", "שְׁמָהּ", "רְבִיעָה", "שֶׁהִיא", "רוֹבַעַת", "אֶת"]) ∧
    (fruitful r true = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.UpperWatersAndTheEarth
