import VerifiedTalmud.Catalog
/-! 1:1:9. Rebbi La (rabbi-ila-jerusalem, written רבי לא) and Rebbi Joḥanan: one carries in all of it; length is the porch’s length in cubits. Samuel limits carrying to four cubits; a shorter porch is carried in whole either way. -/
namespace Talmud.PorchOpenToThePublicDomain
open Catalog

def words : List String := ["אֶכְּסֶדְרָא", "שֶׁנִּפְרְצָה", "לִמְלוֹאָהּ", "לִרְשׁוּת", "הָרַבִּים.", "רִבִּי", "לָא", "[רַב]", "וְרִבִּי", "יוֹחָנָן", "תְּרֵיהוֹן", "אָמְרִין.", "מְטַלְטְלִין", "בְּכוּלָּהּ.", "שְׁמוּאֵל", "אָמַר.", "אֵין", "מְטַלְטְלִין", "בָהּ", "אֶלָּא", "בְאַרְבַּע", "אַמּוֹת.", "אָמַר", "רִבִּי", "יוֹסֵי.", "וְלֹא", "מוֹדֵי", "שְׁמוּאֵל", "בְּמָבוֹי", "שֶׁהוּא", "מְקוּרֶה", "לְמַעֲלָה", "מֵעֶשְׂרִים", "אַמָּה", "שֶׁהוּא", "כָשֵׁר.", "אֶלָּא", "מִיסְבּוֹר", "סְבַר", "שְׁמוּאֵל.", "וְהוּא", "שֶׁיְּהֵא", "כָּל", "הֶכְשֵׁר", "קוֹרָה", "בְּתוֹךְ", "עֶשְׂרִים.", "אָתָא", "רִבִּי", "אָחָא", "רִבִּי", "חִינְנָא", "בְשֵׁם", "רִבִּי", "הוֹשַׁעְיָה.", "וְהוּא", "שֶׁיְּהֵא", "הֶכְשֵׁר", "הַקּוֹרָה", "בְּתוֹךְ", "עֶשְׂרִים.", "אָמַר", "רִבִּי", "יוֹסֵי.", "וַאֲפִילוּ", "דִסְבַר", "שְׁמוּאֵל", "בְּמָבוֹי", "הַמְקוּרֶה", "לְמַעֲלָה", "מֵעֶשְׂרִים", "אַמָּה", "כָשֵׁר.", "לֹא", "דָמִי", "מָבוֹי", "לָאֶכְּסֶדְרָא.", "מָבוֹי", "נַעֲשֶׂה", "לְתַשְׁמִישׁ", "בָּתִּים.", "אֶכְּסֶדְרָא", "לֹא", "נַעֲשִׂית", "אֶלָּא", "לְתַשְׁמִישׁ", "דָּבָר.", "אִילּוּ", "מָבוֹי", "שֶׁאֵינוֹ", "מְקוּרֶה", "וְנָתַן", "הַקּוֹרָה", "בְּתוֹךְ", "עֶשְׂרִים", "שֶׁמָּא", "אֵינוֹ", "כָשֵׂר.", "אִילּוּ", "אֶכְּסֶדְרָה", "שֶׁאֵינָהּ", "מְקוּרָה", "וְנָתַן", "הַקּוֹרָה", "בְּתוֹךְ", "עֶשְׂרִים", "שֶׁמָּא", "כְלוּם", "הוּא."]

abbrev carryCubits (samuel : Bool) (length : Nat) : Nat := if samuel then min 4 length else length

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 5).take 2 = ["רִבִּי", "לָא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 8).take 2 = ["וְרִבִּי", "יוֹחָנָן"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 14).take 1 = ["שְׁמוּאֵל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 8).take 4 = ["וְרִבִּי", "יוֹחָנָן", "תְּרֵיהוֹן", "אָמְרִין."]) ∧
    (carryCubits false 10 = 10) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 14).take 7 = ["שְׁמוּאֵל", "אָמַר.", "אֵין", "מְטַלְטְלִין", "בָהּ", "אֶלָּא", "בְאַרְבַּע"]) ∧
    (carryCubits true 10 = 4 ∧ carryCubits true 3 = carryCubits false 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PorchOpenToThePublicDomain
