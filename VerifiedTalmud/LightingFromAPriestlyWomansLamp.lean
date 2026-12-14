import VerifiedTalmud.Catalog
/-! 11:5:6–7. The flags mark working for a priest and working for an Israelite; the baraita allows the first and not the second. The first flag marks the time of the wolf packs, when the rule was made; the second a court that later annulled it. None did, so the rule stands. Rebbi Huna (רבי הונא) is linked to rebbi-huna; the school of Rebbi Yannai to the-house-of-rebbi-yanna. -/
namespace Talmud.LightingFromAPriestlyWomansLamp
open Catalog

def paragraph6 : List String := ["תַּנֵּי", "בַּת", "יִשְׂרָאֵל", "שֶׁנִּכְנְסָה", "לַעֲשׂוֹת", "צְרָכָיו", "שֶׁל", "כֹּהֵן", "אֲבָל", "לֹא", "שֶׁל", "יִשְׂרָאֵל."]
def paragraph7 : List String := ["תַּנֵּי", "בַּת", "יִשְׂרָאֵל", "שֶׁנִּכְנְסָה", "לְהַדְלִיק", "מִכֹּהֶנֶת", "טוֹבֶלֶת", "פְּתִילָהּ", "שֶׁמֶן", "שְׂרֵיפָה", "וּמַדְלֶקֶת.", "רִבִּי", "הוּנָא", "בְשֵׁם", "דְּבֵי", "רִבִּי", "יַנַּאי", "שְׁעַת", "מִשְׁלַחַת", "זְאֵיבִים", "הָיְיתָה", "וְלֹא", "עָמַד", "בֵּית", "דִּין", "וּבִיטֵּל.", "כְּמַה", "דְתֵימַר", "תַּמָּן", "לֹא", "עָמַד", "בֵּית", "דִּין", "וּבִיטֵּל", "אַף", "הָכָא", "לֹא", "עָמַד", "בֵּית", "דִּין", "וּבִיטֵּל."]

def words : List String := paragraph6 ++ paragraph7
abbrev mayServe (forPriest forIsrael : Bool) : Bool := forPriest && !forIsrael
abbrev mayDip (wolfPacks annulled : Bool) : Bool := wolfPacks && !annulled

def inPassage (p : Person) : Bool :=
  if p = «rebbi-huna» then decide ((words.drop 23).take 3 = ["רִבִּי", "הוּנָא", "בְשֵׁם"]) else
  if p = «the-house-of-rebbi-yanna» then decide ((words.drop 26).take 3 = ["דְּבֵי", "רִבִּי", "יַנַּאי"]) else
  false

theorem textualCase (p i : Bool) :
    (inPassage «rebbi-huna» = true ∧
     inPassage «the-house-of-rebbi-yanna» = true ∧
     (words.drop 0).take 8 = ["תַּנֵּי", "בַּת", "יִשְׂרָאֵל", "שֶׁנִּכְנְסָה", "לַעֲשׂוֹת", "צְרָכָיו", "שֶׁל", "כֹּהֵן"]) ∧
    (mayServe p i = true ↔ (p = true ∧ i = false)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases i <;> decide

theorem consequence (w a : Bool) :
    (inPassage «rebbi-huna» = true ∧
     inPassage «the-house-of-rebbi-yanna» = true ∧
     (words.drop 29).take 9 = ["שְׁעַת", "מִשְׁלַחַת", "זְאֵיבִים", "הָיְיתָה", "וְלֹא", "עָמַד", "בֵּית", "דִּין", "וּבִיטֵּל."]) ∧
    (mayDip w a = true ↔ (w = true ∧ a = false)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases a <;> decide

end Talmud.LightingFromAPriestlyWomansLamp
