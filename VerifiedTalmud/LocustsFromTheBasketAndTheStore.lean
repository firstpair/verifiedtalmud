import VerifiedTalmud.Catalog
/-! 2:9:1. The first flag marks locusts taken from the shopkeeper’s basket, the second that he may sprinkle them with wine there. Locusts from the storehouse are permitted. The first flag marks a Jew watching the milking, the second a Gentile milker. Watching removes the concern of mixing in milk of an impure animal. -/
namespace Talmud.LocustsFromTheBasketAndTheStore
open Catalog

def words : List String := ["משנה:", "אֵילּו", "מוּתָּרִין", "בַּאֲכִילָה", "חָלָב", "שֶׁחֲלָבוֹ", "גוֹי", "וְיִשְׂרָאֵל", "רוֹאֵהוּ", "וְהַדְּבָשׁ.", "וְהַדַּבְדָּבְנִיּוֹת", "אַף", "עַל", "פִּי", "שֶׁמְּנַטְּפוֹת", "אֵין", "בָּהֶן", "מִשּׁוּם", "הֶכְשֵׁר", "מַשְׁקֶה.", "וּכְבָשִׁים", "שֶׁאֵין", "דַּרְכָּן", "לָתֵת", "בָּהֶן", "יַיִן", "וָחוֹמֶץ.", "וְטָרִית", "שֶׁאֵינָהּ", "טְרוּפָה", "וְצִיר", "שֶׁיֶּשׁ", "בּוֹ", "דָּגָה", "וְעָלֶה", "שֶׁל", "חִלְתִּית", "וְזֵיתֵי", "קֻלוּסְקָא", "הַמְגוּלְגָּלִין.", "רִבִּי", "יוֹסֵי", "אוֹמֵר", "הַשְּׁלוּחִין", "אֲסוּרִין.", "וְהַחֲגָבִים", "מִן", "הַסְּלִילָה", "אֲסוּרִין", "וּמִן", "הַהֶפְתֵּק", "מוּתָּרִין.", "וְכֵן", "לַתְּרוּמָה:"]

abbrev locustsAllowed (fromBasket maySprinkle : Bool) : Bool := !(fromBasket && maySprinkle)
abbrev milkAllowed (jewWatched gentileMilked : Bool) : Bool := jewWatched || !gentileMilked

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 40).take 4 = ["רִבִּי", "יוֹסֵי", "אוֹמֵר", "הַשְּׁלוּחִין"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 45).take 6 = ["וְהַחֲגָבִים", "מִן", "הַסְּלִילָה", "אֲסוּרִין", "וּמִן", "הַהֶפְתֵּק"]) ∧
    (locustsAllowed true true = false ∧ locustsAllowed false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 4).take 5 = ["חָלָב", "שֶׁחֲלָבוֹ", "גוֹי", "וְיִשְׂרָאֵל", "רוֹאֵהוּ"]) ∧
    (milkAllowed true g = true ∧ milkAllowed false true = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.LocustsFromTheBasketAndTheStore
