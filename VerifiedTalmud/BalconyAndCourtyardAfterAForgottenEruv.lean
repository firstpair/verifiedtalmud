import VerifiedTalmud.Catalog
/-! 8:3:1–2. Anything ten handbreadths high goes to the balcony, lower to the courtyard; only if it is near (within four handbreadths). The model takes the height and nearness. Rebbi Yudan: a ruin of one person in another’s courtyard, used by the courtyard’s owner, counts as his. Reuben and Simeon are placeholder names, not people. The flag marks the use. -/
namespace Talmud.BalconyAndCourtyardAfterAForgottenEruv
open Catalog

def paragraph1 : List String := ["משנה:", "אַנְשֵׁי", "חָצֵר", "וְאַנְשֵׁי", "מִרְפֶּסֶת", "שֶׁשָּׁכְחוּ", "וְלֹא", "עֵירְבוּ", "כָּל", "שֶׁגָּבוֹהַּ", "עֲשָׂרָה", "טְפָחִים", "לַמִּרְפֶּסֶת", "פָּחוּת", "מִכָּן", "לֶחֲצֵר.", "חוּלְיַת", "הַבּוֹר", "וְהַסֶּלַע", "גְּבוֹהִים", "עֲשָׂרָה", "טְפָחִים", "לַמִּרְפֶּסֶת", "פָּחוּת", "מִיכָּן", "לֶחָצֵר.", "בַּמֶּה", "דְבָרִים", "אֲמוּרִים", "בִּסְמוּכָה", "אֲבָל", "בְּמוּפְלֶגֶת", "אֲפִילוּ", "הִיא", "גְבוֹהָה", "עֲשָׂרָה", "טְפָחִים", "לֶחָצֵר.", "אֵי", "זוֹ", "הִיא", "סְמוּכָה", "כָּל", "שֶׁאֵינָהּ", "רְחוֹקָה", "אַרְבָּעָה", "טְפָחִים:"]
def paragraph2 : List String := ["הלכה:", "פיס׳.", "וְלֹא", "שֶׁל", "תַּחְתּוֹנִים", "הִיא.", "אָמַר", "רִבִּי", "יוּדָן.", "זֹאת", "אוֹמֶרֶת.", "חוּרְבַת", "רְאוּבֶן", "בְּתוֹךְ", "חָצֵר", "שִׁמְעוֹן", "וְשִׁמְעוֹן", "מִשְׁתַּמֵּשׁ", "בָּהּ.", "כְּמִי", "שֶׁהִיא", "שֶׁלּוֹ."]

def words : List String := paragraph1 ++ paragraph2
abbrev belongsTo (height : Nat) (near : Bool) : String := if decide (height ≥ 10) && near then "balcony" else "courtyard"
abbrev usersOwn (p : Person) (uses : Bool) : Bool := decide (p = «rabbi-yudan») && uses

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yudan» then decide ((words.drop 54).take 2 = ["רִבִּי", "יוּדָן."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yudan» = true ∧
     (words.drop 8).take 8 = ["כָּל", "שֶׁגָּבוֹהַּ", "עֲשָׂרָה", "טְפָחִים", "לַמִּרְפֶּסֶת", "פָּחוּת", "מִכָּן", "לֶחֲצֵר."]) ∧
    (belongsTo 10 true = "balcony" ∧ belongsTo 9 true = "courtyard" ∧ belongsTo 10 false = "courtyard") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (u : Bool) :
    (inPassage «rabbi-yudan» = true ∧
     (words.drop 53).take 16 = ["אָמַר", "רִבִּי", "יוּדָן.", "זֹאת", "אוֹמֶרֶת.", "חוּרְבַת", "רְאוּבֶן", "בְּתוֹךְ", "חָצֵר", "שִׁמְעוֹן", "וְשִׁמְעוֹן", "מִשְׁתַּמֵּשׁ", "בָּהּ.", "כְּמִי", "שֶׁהִיא", "שֶׁלּוֹ."]) ∧
    (usersOwn «rabbi-yudan» u = u) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.BalconyAndCourtyardAfterAForgottenEruv
