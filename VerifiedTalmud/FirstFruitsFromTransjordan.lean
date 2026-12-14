import VerifiedTalmud.Catalog
/-! 1:8:1. The first flag says the fruit comes from Transjordan; the second that Rebbi Yose the Galilean is followed. The anonymous list includes Transjordan. He excludes Transjordan, which is not a land flowing with milk and honey; on his view fruit from there is not brought. -/
namespace Talmud.FirstFruitsFromTransjordan
open Catalog

def words : List String := ["משנה:", "אֵילּוּ", "קוֹרִין", "וּמְבִיאִין", "וְקוֹרִין", "מִן", "הָעֲצֶרֶת", "וְעַד", "הֶחָג.", "מִשִּׁבְעַת", "הַמִּינִים", "מִן", "הַפֵּירוֹת", "שֶׁבֶּהָרִים", "מִן", "הַתְּמָרוֹת", "שֶׁבָּעֲמָקִים", "וּמִזֵּיתֵי", "שֶׁמֶן", "וּמֵעֵבֶר", "לַיַּרְדֵּן.", "רִבִּי", "יוֹסֵי", "הַגָּלִילִי", "אוֹמֵר", "אֵין", "מְבִיאִין", "בִּכּוּרִים", "מֵעֵבֶר", "לַיַּרְדֵּן", "שֶׁאֵינָהּ", "אֶרֶץ", "זָבַת", "חָלָב", "וּדְבָשׁ."]

abbrev bringsFirstFruits (fromTransjordan followsYoseGalilean : Bool) : Bool := !(fromTransjordan && followsYoseGalilean)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 21).take 4 = ["רִבִּי", "יוֹסֵי", "הַגָּלִילִי", "אוֹמֵר"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 17).take 4 = ["וּמִזֵּיתֵי", "שֶׁמֶן", "וּמֵעֵבֶר", "לַיַּרְדֵּן."]) ∧
    (bringsFirstFruits t false = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 21).take 9 = ["רִבִּי", "יוֹסֵי", "הַגָּלִילִי", "אוֹמֵר", "אֵין", "מְבִיאִין", "בִּכּוּרִים", "מֵעֵבֶר", "לַיַּרְדֵּן"]) ∧
    (bringsFirstFruits true y = !y) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.FirstFruitsFromTransjordan
