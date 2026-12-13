import VerifiedTalmud.Catalog
/-! 3:4:3. The ten measures in Rabbi Yose’s positive oath include one of carrion. Exactly nine measures of slaughtered meat remain. On Rabbi Yose’s inference for the joint undertaking, splitting off the exempt portion and binding the rest would change the count by nine. This concerns the affirmative oath. -/
namespace Talmud.YoseAndTheTenOliveMeasures
open Catalog

def words : List String := ["רִבִּי", "בָּא", "בַּר", "מָמָל", "בָּעֵי.", "עַל", "דַּעַת", "רִבִּי", "יוֹחָנָן", "דְּאָמַר.", "בְּכוֹלֵל", "שְׁבוּעוֹת", "חָלוֹת", "עַל", "הָאִיסּוּרִין", "נִיתְנֵי.", "שְׁבוּעָה", "שֶׁלֹּא", "אוֹכַל.", "וְאָכַל.", "אָמַר", "רִבִּי", "זֵירָא.", "כָּל", "יוֹמוֹי", "דְרִבִּי", "בָּא", "בַּר", "מָמָל", "לֹא", "אַשְׁכַּחְנָן", "תּוֹתְבָהּ.", "וּמִן", "דִּדְמָךְ", "אַשְׁכַּחְנָן", "תּוֹתְבָהּ.", "מָה", "נָן", "קַיָימִין.", "אִם", "בָּאוֹמֵר.", "שְׁבוּעָה", "שֶׁלֹּא", "אוֹכַל", "בָּשָׂר", "כָּל", "יְמוֹת", "הַשָּׁנָה", "וְהַפֶּסַח", "בְּתוֹכָן.", "שֶׁלֹּא", "אוֹכַל", "עֲשֶׂרֶת", "יָמִים", "הַלָּלוּ", "וְיוֹם", "הַכִּיפּוּרִים", "בְּתוֹכָן.", "בְּמֵיחַל", "שְׁבוּעָה", "עַל", "הָאִיסּוּרִין.", "אָמַר", "רִבִּי", "יוֹסֵי.", "וְתִשְׁמַע", "מִינָהּ.", "הָיוּ", "לְפָנָיו", "זֵתִים", "שֶׁלִּשְׁחוּטָה", "וְאֶחָד", "שֶׁלִּנְבֵילָה", "וְאָמַר.", "שְׁבוּעָה", "שֶׁאוֹכַל", "עֲשֶׂרֶת", "זֵיתִים", "אֵילּוּ.", "כֵּיוָן", "שֶׁפָּטוּר", "עַל", "הַנְּבֵילָה", "פָּטוּר", "אַף", "עַל", "הַשְּׁאָר."]

def boundCount (ordinary excluded : Nat) := if excluded = 0 then ordinary else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rav-zera» then decide ((words.drop 21).take 2 = ["רִבִּי", "זֵירָא."]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 63).take 2 = ["רִבִּי", "יוֹסֵי."]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 71).take 2 = ["וְאֶחָד", "שֶׁלִּנְבֵילָה"] ∧
     (words.drop 74).take 5 = ["שְׁבוּעָה", "שֶׁאוֹכַל", "עֲשֶׂרֶת", "זֵיתִים", "אֵילּוּ."]) ∧
    (n + 1 = 10 → n = 9) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 79).take 8 = ["כֵּיוָן", "שֶׁפָּטוּר", "עַל", "הַנְּבֵילָה", "פָּטוּר", "אַף", "עַל", "הַשְּׁאָר."]) ∧
    (n + 1 = 10 → boundCount n 0 = boundCount n 1 + 9) := by
  refine ⟨by decide, ?_⟩
  simp [boundCount]

end Talmud.YoseAndTheTenOliveMeasures
