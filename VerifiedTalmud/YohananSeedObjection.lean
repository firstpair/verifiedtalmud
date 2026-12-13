import VerifiedTalmud.Catalog
/-! 2:2:9. Test Rabbi Yoḥanan’s proposed seed criterion before the elder’s objection. Two examples yield opposite classifications exactly when their seeds behave differently. An enduring seed would contradict blanket permission under the proposed test only if the example falls in the relevant category. The question challenges that application and Rabbi Yannai refers it to tithes. -/
namespace Talmud.YohananSeedObjection
open Catalog

def words : List String := ["רִבִּי", "יוֹחָנָן", "אָזַל", "לְחָד", "אָתָר", "אָמַר", "אֲנָא", "בֶּן", "עַזַּיי", "דְּהָכָא.", "אָתָא", "חַד", "סָב", "שָׁאַל", "לֵיהּ.", "אָמַר", "גִּידּוּלֵי", "תְרוּמָה", "תְרוּמָה", "וְגִידּוּלֵי", "גִידּוּלִין", "חוּלִין.", "אֲבָל", "טֵבֵל", "וּמַעֲשֵׂר", "שֵׁינִי", "וּמַעֲשֵׂר", "רִאשׁוֹן", "וּסְפִיחֵי", "שְׁבִיעִית", "וּתְרוּמַת", "חוּץ", "לָאָרֶץ", "הַמְּדוּמָּע", "וְהַבִּיכּוּרִין", "גִּידוּלֵיהֶן", "חוּלִין.", "תַּמָּן", "אַתְּ", "אָמַר", "גִּידּוּלֵיהֶן", "מוּתָּרִין.", "וְהָכָא", "אַתְּ", "אָמַר", "גִּידּוּלֵיהֶן", "אֲסוּרִין.", "אָמַר", "לֵיהּ.", "הֵן", "דְּתֵימַר", "גִּידּוּלֵיהֶן", "מוּתָּרִין", "בְּדָבָר", "שֶׁזַּרְעוֹ", "כָלָה.", "וְהֵן", "דְּתֵימַר", "גִּידּוּלֵיהֶן", "אֲסוּרִין", "בְּדָבָר", "שֶׁאֵין", "זַרְעוֹ", "כָלָה.", "אָמַר", "לֵיהּ", "וְהָתַנִּינָן", "אֵי", "זֶהוּ", "דָבָר", "שֶׁאֵין", "זַרְעוֹ", "כָלָה.", "כְּגוֹן", "הַלּוּף", "וְהַשּׁוּם", "וְהַבְּצָלִים.", "וְהַלּוּף", "וְהַשּׁוּם", "וְהַבְּצָלִים", "חַיָיבִין", "בְּבִיכּוּרִים.", "אָמַר", "אָזַל", "בֶּן", "עַזַּאי", "דְּהָכָא", "אַתְּ", "אָמַר.", "שָׁאַל", "לְרִבִּי", "יַנַּאי.", "אָמַר", "לֵיהּ", "לְמַעֲשֵׂר", "הוּשְׁבָה", "דָּבָר", "שֶׁאֵין", "זַרְעוֹ", "כָלָה."]

def candidate (seedEndures : Bool) := !seedEndures

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «shimon-b-azzai» then decide ((words.drop 84).take 2 = ["בֶּן", "עַזַּאי"]) else
  if p = «rabbi-yannai» then decide ((words.drop 90).take 2 = ["לְרִבִּי", "יַנַּאי."]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 51).take 5 = ["גִּידּוּלֵיהֶן", "מוּתָּרִין", "בְּדָבָר", "שֶׁזַּרְעוֹ", "כָלָה."] ∧
     (words.drop 58).take 6 = ["גִּידּוּלֵיהֶן", "אֲסוּרִין", "בְּדָבָר", "שֶׁאֵין", "זַרְעוֹ", "כָלָה."]) ∧
    (candidate a ≠ candidate b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (applies : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 74).take 3 = ["הַלּוּף", "וְהַשּׁוּם", "וְהַבְּצָלִים."] ∧
     (words.drop 80).take 2 = ["חַיָיבִין", "בְּבִיכּוּרִים."] ∧
     (words.drop 94).take 2 = ["לְמַעֲשֵׂר", "הוּשְׁבָה"]) ∧
    ((applies = true ∧ candidate true ≠ true) ↔ applies = true) := by
  refine ⟨by decide, ?_⟩
  cases applies <;> decide

end Talmud.YohananSeedObjection
