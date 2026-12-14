import VerifiedTalmud.Catalog
/-! 3:8:1–2. The first flag marks women close to the bier, the second follows Rebbi Ismael, who lets those women clap. For his father and mother, and for anyone at a time of pressure or in the rainy season. -/
namespace Talmud.WomenWailingAtTheBier
open Catalog

def paragraph1 : List String := ["משנה:", "אֵין", "מַנִּיחִין", "אֶת", "הַמִּיטָּה", "בָּרְחוֹב", "שֶׁלֹּא", "לְהַרְגִּיל", "אֶת", "הַהֶסְפֵּד.", "וְלֹא", "שֶׁל", "נָשִׁים", "לְעוֹלָם", "מִפְּנֵי", "הַכָּבוֹד.", "נָשִׁים", "בַּמּוֹעֵד", "מְעַנּוֹת", "אֲבָל", "לֹא", "מְטַפְּחוֹת.", "רִבִּי", "יִשְׁמָעֵאל", "אוֹמֵר", "הַסְּמוּכוֹת", "לַמִּיטָּה", "מְטַפְּחוֹת:"]
def paragraph2 : List String := ["הלכה:", "עַל", "כָּל", "הַמֵּתִים", "הוּא", "דוֹחֶה", "בַמִּיטָּה", "וְאֵינוֹ", "מַרְבֶּה", "בָעֲסָקָיו.", "עַל", "אָבִיו", "וְעַל", "אִמּוֹ", "מַרְבֶּה", "בָעֲסָקָיו", "וְאֵינוֹ", "דוֹחֶה", "בַמִּיטָּה.", "אִם", "הָיָה", "שְׁעַת", "דּוֹחַק", "אוֹ", "עוֹנַת", "גְּשָׁמִים", "אֲפִילוּ", "עַל", "אָבִיו", "וְעַל", "אִמּוֹ", "מַרְבֶּה", "בָעֲסָקָיו", "וְאֵינוֹ", "דוֹחֶה", "בַמִּיטָּה.", "שֶׁכָּל", "הַמַּרְבֶּה", "בָעֲסָקָיו", "עַל", "אָבִיו", "וְעַל", "אִמּוֹ", "הֲרֵי", "זֶה", "מְשׁוּבָּח."]

def words : List String := paragraph1 ++ paragraph2
abbrev clapsHands (nearBier yishmaelView : Bool) := nearBier && yishmaelView
abbrev maximizesBusiness (forParent emergency : Bool) := forParent || emergency

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 22).take 4 = ["רִבִּי", "יִשְׁמָעֵאל", "אוֹמֵר", "הַסְּמוּכוֹת"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 16).take 5 = ["נָשִׁים", "בַּמּוֹעֵד", "מְעַנּוֹת", "אֲבָל", "לֹא"]) ∧
    (clapsHands n false = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 47).take 7 = ["אִם", "הָיָה", "שְׁעַת", "דּוֹחַק", "אוֹ", "עוֹנַת", "גְּשָׁמִים"]) ∧
    (maximizesBusiness true false = true ∧ maximizesBusiness false true = true ∧ maximizesBusiness false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WomenWailingAtTheBier
