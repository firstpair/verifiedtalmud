import VerifiedTalmud.Catalog
/-! 8:1:10. On other days it is said so that the lamp does not go out first. Rabbi Ḥanina, set beside Rabbi Yoḥanan, is taken as Rabbi Ḥanina bar Ḥama. One who has wine need not fear that the lamp will go out. -/
namespace Talmud.LampBeforeWine
open Catalog

def words : List String := ["עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "חֲנִינָא", "נִיחָא.", "וְקַשְׁיָא", "עַל", "דְּרִבִּי", "יוֹחָנָן", "אִילּוּ", "בִשְׁאַר", "יְמוֹת", "הַשָּׁנָה", "אֵינוֹ", "מְבָרֵךְ", "עַל", "הַנֵּר", "שֶׁלֹּא", "יִכְבֶּה.", "וְכֹא", "מְבָרֵךְ", "עַל", "הַנֵּר", "שֶׁלֹּא", "יִכְבֶּה.", "מַה", "עֲבַד", "לֵיהּ", "רִבִּי", "יוֹחָנָן", "מִכֵּיוָן", "שֶׁיֵּשׁ", "לוֹ", "יַיִן", "אֵין", "נֵרוֹ", "כוֹבֶה.", "וִיבָרֵךְ", "עַל", "הַנֵּר", "בְּסוֹף.", "שֶׁלֹּא", "לַעֲקוֹר", "זְמָן", "הַשַּׁבָּתוֹת", "הַבָּאוֹת."]

abbrev lampFirst (noWine mayGoOut : Bool) : Bool := noWine && mayGoOut

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 2).take 3 = ["דְּרִבִּי", "חֲנִינָא", "נִיחָא."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 3 = ["דְּרִבִּי", "יוֹחָנָן", "אִילּוּ"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 6 = ["אֵינוֹ", "מְבָרֵךְ", "עַל", "הַנֵּר", "שֶׁלֹּא", "יִכְבֶּה."]) ∧
    (lampFirst true true = true ∧ lampFirst true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 30).take 7 = ["מִכֵּיוָן", "שֶׁיֵּשׁ", "לוֹ", "יַיִן", "אֵין", "נֵרוֹ", "כוֹבֶה."]) ∧
    (lampFirst false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.LampBeforeWine
