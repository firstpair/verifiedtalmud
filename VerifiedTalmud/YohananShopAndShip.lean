import VerifiedTalmud.Catalog
/-! 5:4:7. Compare only the reported rulings for the field, shop and ship under the given rental arrangement. Among the two named views, permission for a shop entails permission for a ship and conversely. -/
namespace Talmud.YohananShopAndShip
open Catalog

def words : List String := ["תַּנֵּי.", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "אוֹמֵר", "מַפְרִין", "עַל", "שָׂדֵהוּ", "וְאֵין", "חוֹשֵׁשׁ", "מִשּׁוּם", "רִבִּית.", "כֵּיצַד.", "קִיבֵּל", "הֵימֶינּוּ", "בְּי̇", "כוֹרִין", "חִטִּין.", "אָמַר", "לוֹ.", "תֵּן", "לִי", "סֶלַע", "אֶחָד", "וַאֲנִי", "נוֹתֵן", "לָךְ", "י̇ב̇", "כּוֹרִין", "לַגּוֹרֶן", "מוּתָּר.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "מִפְּנֵי", "שֶׁהַשָּׂדֶה", "מְצוּיָה", "לְהִתְבָּרֵךְ.", "רֵישׁ", "לָקִישׁ", "אָמַר.", "נַעֲשֶׂה", "כְמַשְׂכִּיר", "לוֹ", "שָׂדֶה", "בְיוֹקֶר.", "מַה", "בֵינֵיהוֹן.", "חֲנוּת", "וּסְפִינָּה.", "מָאן", "דָּמַר.", "מִפְּנֵי", "שֶׁהַשָּׂדֶה", "מְצוּיָה", "לְהִתְבָּרֵךְ.", "מַפְרִין", "עַל", "חֲנוּת", "וּסְפִינָּה.", "מָאן", "דָּמַר.", "נַעֲשֶׂה", "כְמַשְׂכִּיר", "לוֹ", "שָׂדֶה", "בְיוֹקֶר.", "חֲנוּת", "וּסְפִינָּה", "אֵין", "מַפְרִין.", "אָמַר", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא.", "בְּפֵירוּשׁ", "פְּלִיגֵי.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "מַפְרִין", "עַל", "חֲנוּת", "וּסְפִינָּה.", "רֵישׁ", "לָקִישׁ", "אָמַר.", "אֵין", "מַפְרִין.", "מַתְנִיתָא", "מְסַיְיעָא", "לְרֵישׁ", "לָקִישׁ.", "אֵין", "מַפְרִין", "עַל", "חֲנוּת", "וּסְפִינָּה", "וְעַל", "דָּבָר", "שֶׁאֵינוֹ", "עוֹשֶׂה", "בְגוּפוֹ."]

inductive Asset where
 | field | shop | ship
 deriving DecidableEq
def extension (p : Person) (a : Asset) := p = «rabbi-yochanan-b-napacha» ∨ (p = «rabbi-shimon-b-lakish» ∧ a = .field)

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 4).take 1 = ["גַּמְלִיאֵל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 33).take 1 = ["יוֹחָנָן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 40).take 1 = ["לָקִישׁ"]) else
  false

theorem textualCase (a : Asset) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 1).take 8 = ["רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "אוֹמֵר", "מַפְרִין", "עַל", "שָׂדֵהוּ"] ∧
     (words.drop 79).take 12 = ["רִבִּי", "יוֹחָנָן", "אָמַר.", "מַפְרִין", "עַל", "חֲנוּת", "וּסְפִינָּה.", "רֵישׁ", "לָקִישׁ", "אָמַר.", "אֵין", "מַפְרִין."]) ∧
    ((extension «rabbi-yochanan-b-napacha» a ∧ ¬ extension «rabbi-shimon-b-lakish» a) ↔ a = .shop ∨ a = .ship) := by
  refine ⟨by decide, ?_⟩
  cases a <;> unfold extension <;> decide

theorem consequence (p : Person) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 47).take 4 = ["מַה", "בֵינֵיהוֹן.", "חֲנוּת", "וּסְפִינָּה."] ∧
     (words.drop 95).take 5 = ["אֵין", "מַפְרִין", "עַל", "חֲנוּת", "וּסְפִינָּה"]) ∧
    (extension p .shop ↔ extension p .ship) := by
  refine ⟨by decide, ?_⟩
  simp [extension]

end Talmud.YohananShopAndShip
