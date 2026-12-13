import VerifiedTalmud.Catalog
/-! 7:3:6. Rabbi Yose son of Rabbi Bon questions a count based on being among the arrivals. Given the stated group of ten, counting the surrounding crowd as well preserves ten only if there are no outsiders. The alternative comparison selects the sons of Israel. Subtracting the other arrivals recovers ten exactly when the total exceeds their number by ten. The first report in Rabbi Yoḥanan’s name also gives ten. -/
namespace Talmud.TenSonsInTheAssemblyArgument
open Catalog

def words : List String := ["מְנַיִין", "לְעֵדָה", "שֶׁהִיא", "עֲשָׂרָה.", "רִבִּי", "בָּא", "וְרִבִּי", "יָסָא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "נֶאֱמַר", "כַּאן", "עֵדָה", "וְנֶאֱמַר", "לְהַלָּן", "עֵדָה.", "מַה", "עֵדָה", "שֶׁנֵּאֱמַר", "לְהַלָּן", "עֲשָׂרָה.", "אַף", "עֵדָה", "שֶׁנֵּאֱמַר", "כַּאן", "עֲשָׂרָה.", "אָמַר", "רִבִּי", "סִימוֹן", "נֶאֱמַר", "כַּאן", "תּוֹךְ", "וְנֵאֱמַר", "לְהַלָּן", "תּוֹךְ", "וַיָּבֹאוּ", "בְּנֵי", "יִשְׂרָאֵל", "לִשְׁבּוֹר", "בָּר", "בְּתוֹךְ", "הַבָּאִים.", "מַה", "תוֹךְ", "הָאָמוּר", "לְהַלָּן", "עֲשָׂרָה.", "אַף", "כַּאן", "עֲשָׂרָה.", "אֲמַר", "לֵיהּ", "רִבִּי", "יוֹסֵי", "בֵּי", "רִבִּי", "בּוּן", "כִּי", "אִם", "מִתּוֹךְ", "אַתְּ", "יְלִיף", "לָהּ", "סַגִּין", "אִינוּן.", "אֶלָּא", "נֶאֱמַר", "כַּאן", "בְּנֵי", "יִשְׂרָאֵל", "וְנֶאֱמַר", "לְהַלָּן", "בְּנֵי", "יִשְׂרָאֵל.", "מַה", "בְּנֵי", "יִשְׂרָאֵל", "שֶׁנֶּאֱמַר", "לְהַלָּן", "עֲשָׂרָה.", "אַף", "כַּאן", "עֲשָׂרָה."]

def among (sons others : Nat) := sons + others

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 9).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 53).take 5 = ["רִבִּי", "יוֹסֵי", "בֵּי", "רִבִּי", "בּוּן"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 0).take 4 = ["מְנַיִין", "לְעֵדָה", "שֶׁהִיא", "עֲשָׂרָה."] ∧
     (words.drop 58).take 8 = ["כִּי", "אִם", "מִתּוֹךְ", "אַתְּ", "יְלִיף", "לָהּ", "סַגִּין", "אִינוּן."]) ∧
    (among 10 n = 10 ↔ n = 0) := by
  refine ⟨by decide, ?_⟩
  unfold among
  omega

theorem consequence (total others : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 75).take 9 = ["מַה", "בְּנֵי", "יִשְׂרָאֵל", "שֶׁנֶּאֱמַר", "לְהַלָּן", "עֲשָׂרָה.", "אַף", "כַּאן", "עֲשָׂרָה."]) ∧
    (total - others = 10 ↔ total = 10 + others) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TenSonsInTheAssemblyArgument
