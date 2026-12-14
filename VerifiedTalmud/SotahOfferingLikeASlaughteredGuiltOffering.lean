import VerifiedTalmud.Catalog
/-! 3:6:2–3. The first flag marks impurity, the second that the offering was already sanctified in a Temple vessel; before that it is redeemed. The first flag marks that the suspended guilt offering was slaughtered, the second that its owner learned only afterwards that he was not liable. Rebbi Mattaniah compares the confessing wife’s offering to that slaughtered offering, whose meat is burned. -/
namespace Talmud.SotahOfferingLikeASlaughteredGuiltOffering
open Catalog

def paragraph2 : List String := ["הלכה:", "נִטְמֵאת", "מִנְחָתָהּ", "עַד", "שֶׁלֹּא", "קָדְשָׁה", "בַכֶּלִי", "כול׳.", "תַּנֵּי.", "נִיטְמֵאת", "מִנְחָתָהּ", "עַד", "שֶׁלֹּא", "קָדְשָׁה", "בַכֶּלִי.", "הֲרֵי", "הִיא", "כְּכָל", "הַמְּנָחוֹת", "וְתִיפָּדֶה.", "מִשֶּׁקָּדְשָׁה", "בַכֶּלִי.", "הֲרֵי", "הִיא", "כְּכָל", "הַמְּנָחוֹת", "וְתִישָּׂרֵף."]
def paragraph3 : List String := ["וְהָאוֹמֶרֶת.", "טְמֵיאָה", "אֲנִי.", "לֹא", "כְחַטָּאת", "שֶׁמֵּתוּ", "בְּעָלֵיהָ", "הִיא.", "וְחַטָּאת", "שֶׁמֵּתוּ", "בְּעָלֵיהָ", "יֵלְכוּ", "הַמָּעוֹת", "לְיַם", "הַמֶּלַח.", "דַּמְיָיא", "לְאָשָׁם", "תָּלוּי.", "אִם", "לְאָשָׁם", "תָּלוּי.", "אֲפִילוּ", "מִשֶּׁקָדְשָׁה", "בַכֶּלִי.", "אָמַר", "רִבִּי", "מַתַּנְיָיה.", "דַּמְיָא", "לְאָשָׁם", "תָּלוּי", "שֶׁנִּשְׁחַט.", "דְּתַנִּינָן", "תַּמָּן.", "אִם", "מִשֶּׁנִּשְׁחַט", "נוֹדַע", "לוֹ.", "הַדָּם", "יִשָּׁפֵךְ", "וְהַבָּשָׂר", "יֵצֵא", "לְבֵית", "הַשְּׂרֵיפָה."]

def words : List String := paragraph2 ++ paragraph3
abbrev burned (impure sanctifiedInVessel : Bool) := impure && sanctifiedInVessel
abbrev burnedOnDiscovery (slaughtered discoveredAfter : Bool) := slaughtered && discoveredAfter

def inPassage (p : Person) : Bool :=
  if p = «rebbi-mattaniah» then decide ((words.drop 51).take 3 = ["אָמַר", "רִבִּי", "מַתַּנְיָיה."]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rebbi-mattaniah» = true ∧
     (words.drop 20).take 7 = ["מִשֶּׁקָּדְשָׁה", "בַכֶּלִי.", "הֲרֵי", "הִיא", "כְּכָל", "הַמְּנָחוֹת", "וְתִישָּׂרֵף."]) ∧
    (burned true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (d : Bool) :
    (inPassage «rebbi-mattaniah» = true ∧
     (words.drop 64).take 6 = ["הַדָּם", "יִשָּׁפֵךְ", "וְהַבָּשָׂר", "יֵצֵא", "לְבֵית", "הַשְּׂרֵיפָה."]) ∧
    (burnedOnDiscovery true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.SotahOfferingLikeASlaughteredGuiltOffering
