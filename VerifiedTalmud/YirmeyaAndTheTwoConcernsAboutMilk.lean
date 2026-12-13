import VerifiedTalmud.Catalog
/-! 8:3:22. Distinguish the two reasons reported in the passage. Where supervision is taken to remove the mixing concern alone, the combined test changes precisely when mixing was the only outstanding concern. If the concerns vary independently, a classifier told only whether the first is present cannot recover the conjunction of both clearance conditions. These are categories of the ancient discussion. -/
namespace Talmud.YirmeyaAndTheTwoConcernsAboutMilk
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יִרְמְיָה", "חָלָב", "שֶׁל", "גּוֹי", "לָמָּה", "אָסוּר.", "מִפְּנֵי", "תַעֲרוֹבֶת", "בְּהֵמָה", "טְמֵאָה.", "וְתַנִּינָן", "עוֹמֵד", "הוּא", "גוֹי", "וְחוֹלֵב", "בָּעֶדֶר", "וְיִשְׂרָאֵל", "עוֹמֵד", "עַל", "גַּבָּיו", "וְאֵינוֹ", "חוֹשֵׁשׁ.", "רָבָא", "בְשֵׁם", "רַב", "יְהוּדָה", "רִבִּי", "סִימוֹן", "בְּשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "חָלָב", "שֶׁל", "גּוֹי", "לָמָּה", "אָסוּר.", "מִפְּנֵי", "הַגִּילּוּי.", "וְיַעֲמִיד", "אָמַר", "רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק", "מִפְּנֵי", "הָאֵירֶס", "הָעוֹמֵד", "בֵּין", "הַנְּקָבִים."]

def clears (mixture openVessel : Bool) := !mixture && !openVessel

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 1).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 26).take 2 = ["רַב", "יְהוּדָה"]) else
  if p = «rabbi-simon» then decide ((words.drop 28).take 2 = ["רִבִּי", "סִימוֹן"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 31).take 4 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי"]) else
  if p = «rabbi-shmuel-b-yitzhak» then decide ((words.drop 44).take 5 = ["רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק"]) else
  false

theorem textualCase (m o : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-simon» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     (words.drop 8).take 4 = ["מִפְּנֵי", "תַעֲרוֹבֶת", "בְּהֵמָה", "טְמֵאָה."] ∧
     (words.drop 18).take 6 = ["וְיִשְׂרָאֵל", "עוֹמֵד", "עַל", "גַּבָּיו", "וְאֵינוֹ", "חוֹשֵׁשׁ."] ∧
     (words.drop 40).take 2 = ["מִפְּנֵי", "הַגִּילּוּי."]) ∧
    (clears m o ≠ clears false o ↔ m = true ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases o <;> decide

theorem consequence  :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-simon» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     (words.drop 3).take 5 = ["חָלָב", "שֶׁל", "גּוֹי", "לָמָּה", "אָסוּר."] ∧
     (words.drop 40).take 2 = ["מִפְּנֵי", "הַגִּילּוּי."] ∧
     (words.drop 49).take 5 = ["מִפְּנֵי", "הָאֵירֶס", "הָעוֹמֵד", "בֵּין", "הַנְּקָבִים."]) ∧
    (¬ ∃ f : Bool → Bool, ∀ m o, f m = clears m o) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩; have k := (h false false).symm.trans (h false true); contradiction

end Talmud.YirmeyaAndTheTwoConcernsAboutMilk
