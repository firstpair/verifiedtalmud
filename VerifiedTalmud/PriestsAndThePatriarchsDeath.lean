import VerifiedTalmud.Catalog
/-! 7:1:6. The flags mark permission to become impure for them in life and in death. An argument a fortiori rules out the second without the first; Rebbi Mana is not linked because the name has two bearers. The second flag marks the dead Patriarch being treated as a corpse with no one to bury it, for whom even a priest becomes impure. Rebbi Yannai proclaimed “there is no priesthood today”; the Patriarchs themselves are not linked because the catalog entries for them overlap. -/
namespace Talmud.PriestsAndThePatriarchsDeath
open Catalog

def words : List String := ["וּמָהוּ", "שֶׁיִּטַּמֵּא", "כֹהֵן", "לִכְבוֹד", "הַנָּשִׂיא.", "כַּד", "דָּמָךְ", "רִבִּי", "יוּדָן", "נְשִׂיָיא", "אַכְרִיז", "רִבִּי", "יַנַּאי", "וְאָמַר.", "אֵין", "כְּהוּנָּה", "הַיּוֹם.", "כַּד", "דָּמָךְ", "רִבִּי", "יוּדָן", "נְשִׂיָיא", "בַּר", "בְּרֵיהּ", "דְּרִבִּי", "יוּדָן", "נְשִׂיָיא", "דָּחַף", "רִבִּי", "חִיָיה", "לְרִבִּי", "זְעִירָא", "בַּר", "בָּא", "בִכְנִישְׁתָּא", "דְגוּפְנָא", "דְצִיפּוֹרִין", "וּמִסְאָבֵיהּ.", "כַּד", "דָּמְכַת", "יְהוּדִינַיי", "אַחְתֵּיהּ", "דְּרִבִּי", "יוּדָן", "נְשִׂיָיא", "שָׁלַח", "רִבִּי", "חֲנִינָה", "בָּתַר", "רִבִּי", "מָנָא", "וְלָא", "סְלַק.", "אָמַר", "לֵיהּ.", "אִם", "בְּחַיֵּיהֶן", "אֵין", "מִיטַּמִּין", "לָהֶן", "לֹא", "כָּל", "שֶׁכֵּן", "בְּמִיתָתָן.", "אָמַר", "רִבִּי", "נַסָּא", "בְּמִיתָתָן", "עָשׂוּ", "אוֹתָן", "כְּמֵת", "מִצְוָה."]

abbrev aFortiori (mayInLife mayInDeath : Bool) := mayInLife || !mayInDeath
abbrev priestMayDefile (patriarchDied treatedAsMetMitzvah : Bool) := patriarchDied && treatedAsMetMitzvah

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 10).take 3 = ["אַכְרִיז", "רִבִּי", "יַנַּאי"]) else
  if p = «rebbi-nasa» then decide ((words.drop 64).take 3 = ["אָמַר", "רִבִּי", "נַסָּא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rebbi-nasa» = true ∧
     (words.drop 55).take 8 = ["אִם", "בְּחַיֵּיהֶן", "אֵין", "מִיטַּמִּין", "לָהֶן", "לֹא", "כָּל", "שֶׁכֵּן"]) ∧
    (aFortiori false d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rebbi-nasa» = true ∧
     (words.drop 67).take 4 = ["בְּמִיתָתָן", "עָשׂוּ", "אוֹתָן", "כְּמֵת"]) ∧
    (priestMayDefile true m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.PriestsAndThePatriarchsDeath
