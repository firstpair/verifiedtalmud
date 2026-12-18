import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 3:1:22. A true flag means after death. The argument reasons from life to death. Rabbi Nasa treats the dead of the patriarch’s house like an unattended corpse. -/
namespace Talmud.PriestsAndThePatriarch
open Catalog

def words : List String := ["מַהוּ", "שֶׁיִּטָּמֵא", "כֹּהֵן", "לִכְבוֹד", "הַנָּשִׂיא.", "כַּד", "דָּמָךְ", "רִבִּי", "יוּדָן", "נְשִׂיאָה", "אַכְרִיז", "רִבִּי", "יַנַּאי", "וָמַר", "אֵין", "כְּהוּנָּה", "הַיּוֹם.", "כַּד", "דָּמָךְ", "רִבִּי", "יוּדָה", "נְשִׂיאָה", "בַּר", "בְּרֵיהּ", "דְּרִבִּי", "יוּדָה", "נְשִׂיאָה", "דָּחַף", "רִבִּי", "חִיָיא", "בַּר", "אַבָּא", "לְרִבִּי", "זְעִירָא", "בִכְנִישְׁתָּא", "דְגוּפְנָה", "דְצִיפּוֹרִין", "וּסְאָבֵיהּ.", "כַּד", "דָּמְכַת", "נְהוֹרַאי", "אַחְתֵּיהּ", "דְּרִבִּי", "יְהוּדָה", "נְשִׂיאָה", "שָׁלַח", "רִבִּי", "חֲנִינָה", "בָּתַר", "רִבִּי", "מָנָא", "וְלָא", "סְלִיק.", "אָמַר", "לֵיהּ", "אִם", "בְּחַיֵּיהֶן", "אֵין", "מִטַּמְּאִין", "לָהֶן", "כָּל", "שֶׁכֵּן", "בְּמִיתָתָן.", "אָמַר", "רִבִּי", "נַסָּא", "בְּמִיתָתָן", "עָשׂוּ", "אוֹתָן", "כְּמֵת", "מִצְוָה."]

abbrev manaView (_dead : Bool) := false
abbrev nasaView (dead : Bool) := dead

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 12).take 1 = ["יַנַּאי"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 29).take 3 = ["חִיָיא", "בַּר", "אַבָּא"]) else
  if p = «rav-zera» then decide ((words.drop 33).take 1 = ["זְעִירָא"]) else
  if p = «rebbi-nasa» then decide ((words.drop 65).take 1 = ["נַסָּא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 7).take 3 = ["רִבִּי", "יוּדָן", "נְשִׂיאָה"]) else
  if p = «rabbi-yehudah-nesia-(i)» then decide ((words.drop 19).take 5 = ["רִבִּי", "יוּדָה", "נְשִׂיאָה", "בַּר", "בְּרֵיהּ"]) else
  if p = «nahorai-sister-of-the-prince» then decide ((words.drop 40).take 2 = ["נְהוֹרַאי", "אַחְתֵּיהּ"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 46).take 2 = ["רִבִּי", "חֲנִינָה"]) else
  if p = «mana-berakhot-mourning» then decide ((words.drop 49).take 2 = ["רִבִּי", "מָנָא"]) else
  false

theorem textualCase (d : Bool) :
    (participant «rabi» = true ∧
     participant «rabbi-yehudah-nesia-(i)» = true ∧
     participant «nahorai-sister-of-the-prince» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «mana-berakhot-mourning» = true) ∧
    ((inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rebbi-nasa» = true ∧
     (words.drop 55).take 8 = ["אִם", "בְּחַיֵּיהֶן", "אֵין", "מִטַּמְּאִין", "לָהֶן", "כָּל", "שֶׁכֵּן", "בְּמִיתָתָן."]) ∧
    (manaView d = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (participant «rabi» = true ∧
     participant «rabbi-yehudah-nesia-(i)» = true ∧
     participant «nahorai-sister-of-the-prince» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «mana-berakhot-mourning» = true) ∧
    ((inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rebbi-nasa» = true ∧
     (words.drop 66).take 5 = ["בְּמִיתָתָן", "עָשׂוּ", "אוֹתָן", "כְּמֵת", "מִצְוָה."]) ∧
    (nasaView d ≠ manaView d ↔ d = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.PriestsAndThePatriarch
