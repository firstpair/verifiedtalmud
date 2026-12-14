import VerifiedTalmud.Catalog
/-! 6:5:3–4. The flags mark the words “leave it before me” and “leave it before yourself”. Rabbi Yoḥanan’s saying is given without a source. -/
namespace Talmud.PledgeAndPaidKeeper
open Catalog

def paragraph3 : List String := ["שְׁמוּאֵל", "אָמַר.", "כְּשֶׁאָמַר", "לוֹ.", "הַנַּח", "לְפָנַיי.", "אֲבָל", "אָמַר", "לוֹ.", "הַנַּח", "לְפָנֶיךָ.", "אֵינוֹ", "לֹא", "שׁוֹמֵר", "חִנָּם", "וְלֹא", "שׁוֹמֵר", "שָׂכָר."]
def paragraph4 : List String := ["אָמַר", "רִבִּי", "יוֹחָנָן.", "רוֹצֵה", "אָדָם", "לִיתֵּן", "כַּמָּה", "וְלִמְכּוֹר", "פֵּירוֹתָיו", "עַל", "יְדֵי", "מַשְׁכּוֹן.", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹסֵי", "בֶן", "חֲנִינָה.", "רוֹצֵה", "אָדָם", "לִיתֵּן", "כַּמָּה", "וְלִמְכּוֹר", "פֵּירוֹתָיו", "לְמִי", "שֶׁיְּפַיְיסֶנּוּ", "עַל", "יְדֵי", "מַשְׁכּוֹן."]

def words : List String := paragraph3 ++ paragraph4
abbrev keeper (beforeMe beforeYou : Bool) := beforeMe && !beforeYou
abbrev source (p : Person) : Option Person := if p = «rabbi-abahu» then some «rabbi-yose-b-chanina» else none

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 2 = ["שְׁמוּאֵל", "אָמַר."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 18).take 3 = ["אָמַר", "רִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-abahu» then decide ((words.drop 30).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 34).take 3 = ["יוֹסֵי", "בֶן", "חֲנִינָה."]) else
  false

theorem textualCase (m y : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 11).take 7 = ["אֵינוֹ", "לֹא", "שׁוֹמֵר", "חִנָּם", "וְלֹא", "שׁוֹמֵר", "שָׂכָר."]) ∧
    (keeper m y = true ↔ m = true ∧ y = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases y <;> decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 30).take 7 = ["רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹסֵי", "בֶן", "חֲנִינָה."]) ∧
    (source «rabbi-abahu» = some «rabbi-yose-b-chanina» ∧ source «rabbi-yochanan-b-napacha» = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PledgeAndPaidKeeper
