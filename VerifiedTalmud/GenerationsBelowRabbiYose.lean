import VerifiedTalmud.Catalog
/-! 6:7:3. Give each generation a rank. Rabbi’s comparison puts the most holy against the wholly profane. Rabbi Hillel bar Valles is identified with the catalog’s Rabbi Hillel son of Rabbi Valles. His comparison puts gold against dust; his father is Rabbi Yose. -/
namespace Talmud.GenerationsBelowRabbiYose
open Catalog

def words : List String := ["רִבִּי", "הִלֵּל", "בַּר", "וָולֶס", "בְּעָא", "קוֹמֵי", "רִבִּי.", "מָה", "רָאוּ", "לוֹמַר.", "הֲלָכָה", "כְרִבִּי", "יוֹסֵי.", "אָמַר", "לֵיהּ.", "שֶׁלֹּא", "רְאִיתִיו.", "רִבִּי", "כַּד", "הֲוָה", "בְעֵי", "מַקְשֵׁייה", "עַל", "דְּרִבִּי", "יוֹסֵי", "אָמַר.", "אֲנָן", "עֲלִיבַיָיא", "מַקְשַׁיָיא", "עַל", "דְּרִבִּי", "יוֹסֵי.", "שֶׁכְּשֵׁם", "לְבֵין", "קָדְשֵׁי", "הַקָּדָשִׁים", "לְבֵין", "חוּלֵי", "חוּלִין", "כָּךְ", "בֵּין", "דּוֹרֵינוּ", "לְדוֹרוֹ", "שֶׁלְּרִבִּי", "יוֹסֵי.", "אָמַר", "רִבִּי", "יִשְׁמָעֵאל", "בֵּירִבִּי", "יוֹסֵי.", "כְּשֵׁם", "שֶׁבֵּין", "זָהָב", "לְעָפָר", "כָּךְ", "בֵּין", "דּוֹרֵינוּ", "לְדוֹרוֹ", "שֶׁל", "אַבָּא."]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hillel-b-rabbi-valles» then decide ((words.drop 0).take 4 = ["רִבִּי", "הִלֵּל", "בַּר", "וָולֶס"]) else
  if p = «rabi» then decide ((words.drop 5).take 2 = ["קוֹמֵי", "רִבִּי."]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 11).take 2 = ["כְרִבִּי", "יוֹסֵי."]) else
  if p = «rabbi-yishmael-b-yose» then decide ((words.drop 46).take 4 = ["רִבִּי", "יִשְׁמָעֵאל", "בֵּירִבִּי", "יוֹסֵי."]) else
  false

theorem textualCase (p h ours theirs : Nat) :
    (inPassage «rabbi-hillel-b-rabbi-valles» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yishmael-b-yose» = true ∧
     (words.drop 32).take 13 = ["שֶׁכְּשֵׁם", "לְבֵין", "קָדְשֵׁי", "הַקָּדָשִׁים", "לְבֵין", "חוּלֵי", "חוּלִין", "כָּךְ", "בֵּין", "דּוֹרֵינוּ", "לְדוֹרוֹ", "שֶׁלְּרִבִּי", "יוֹסֵי."]) ∧
    (p < h → ours = p → theirs = h → ours < theirs) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (d g ours theirs : Nat) :
    (inPassage «rabbi-hillel-b-rabbi-valles» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yishmael-b-yose» = true ∧
     (words.drop 50).take 10 = ["כְּשֵׁם", "שֶׁבֵּין", "זָהָב", "לְעָפָר", "כָּךְ", "בֵּין", "דּוֹרֵינוּ", "לְדוֹרוֹ", "שֶׁל", "אַבָּא."]) ∧
    (d < g → ours = d → theirs = g → ours < theirs) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.GenerationsBelowRabbiYose
