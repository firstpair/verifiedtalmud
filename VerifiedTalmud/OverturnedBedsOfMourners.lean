import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 3:1:9. The flags mark sitting on the ground itself and sitting on something close to it. The verse says “towards the ground,” the second only: an overturned couch. The flags mark sleeping on an overturned bed and waking at night. Both versions reported by Rebbi Jonah and Rebbi Yose have him wake and remember that he is a mourner. Rebbi Yose is taken as rabbi-yose-b-zevida by the project’s assumed identification. -/
namespace Talmud.OverturnedBedsOfMourners
open Catalog

def words : List String := ["מְנַיִּין", "לִכְפִיַּית", "הַמִּיטָּה.", "רִבִּי", "קְרִיסְפָּא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "וַיֵּשְׁבוּ", "אִתּוֹ", "לָאָרֶץ.", "עַל", "הָאָרֶץ", "אֵין", "כְּתִיב", "כָּאן", "אֶלָּא", "וַיֵּשְׁבוּ", "אִתּוֹ", "לָאָרֶץ.", "דָּבָר", "שֶׁהוּא", "סָמוּךְ", "לָאָרֶץ.", "מִיכַּן", "שֶׁהָיוּ", "יְשֵׁנִין", "עַל", "גַּבֵּי", "מִיטּוֹת", "כְּפוּפוֹת.", "בַּר", "קַפָּרָא", "אָמַר", "אֵיקוֹנִין", "אַחַת", "טוֹבָה", "הָיָה", "לִי", "בְּתוֹךְ", "בֵּיתָךְ", "וּגְרַמְתָּנִי", "לְכוֹפְפָהּ.", "אַף", "אַתְּ", "כְּפֵה", "מִיטָּתָךְ.", "וְאִית", "דְּמַפְקִין", "לִישְׁנָא", "וְיִכְפֶּה", "כְּפֵה", "הַסַּרְסוּר.", "רִבִּי", "יוֹנָה", "וְרִבִּי", "יוֹסֵי", "תְּרַוֵּיהוֹן", "בְּשֵׁם", "רִבִּי", "שְׁמְעוֹן", "בֶּן", "לָקִישׁ", "חַד", "אָמַר", "מִפְּנֵי", "מַה", "הוּא", "יָשֵׁן", "בְּמִיטָּה", "כְפוּיָה", "שֶׁיְּהֵא", "נוֹעֵר", "בַּלַּיְלָה", "וְנִזְכַּר", "שֶׁהוּא", "אָבֵל.", "וְחָרָנָה", "אָמַר", "מִתּוֹךְ", "שֶׁהוּא", "יָשֵׁן", "עַל", "מִיטָּה", "כְפוּיָה", "הוּא", "נוֹעֵר", "בַּלַּיְלָה", "וְנִזְכַּר", "שֶׁהוּא", "אָבֵל."]

abbrev nearGround (onGround nearIt : Bool) : Bool := !onGround && nearIt
abbrev reminded (sleepsOverturned wakesAtNight : Bool) : Bool := sleepsOverturned && wakesAtNight

def inPassage (p : Person) : Bool :=
  if p = «rebbi-crispus» then decide ((words.drop 3).take 3 = ["רִבִּי", "קְרִיסְפָּא", "בְשֵׁם"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 4 = ["בְשֵׁם", "רִבִּי", "יוֹחָנָן", "וַיֵּשְׁבוּ"]) else
  if p = «bar-kappara» then decide ((words.drop 31).take 3 = ["בַּר", "קַפָּרָא", "אָמַר"]) else
  if p = «rabbi-yonah» then decide ((words.drop 53).take 4 = ["רִבִּי", "יוֹנָה", "וְרִבִּי", "יוֹסֵי"]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 55).take 3 = ["וְרִבִּי", "יוֹסֵי", "תְּרַוֵּיהוֹן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 59).take 5 = ["רִבִּי", "שְׁמְעוֹן", "בֶּן", "לָקִישׁ", "חַד"]) else
  false


def participant (p : Person) : Bool :=
  if p = «book-of-job» then decide ((words.drop 7).take 4 = ["יוֹחָנָן", "וַיֵּשְׁבוּ", "אִתּוֹ", "לָאָרֶץ."]) else
  false

theorem textualCase (g n : Bool) :
    (participant «book-of-job» = true) ∧
    ((inPassage «rebbi-crispus» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «bar-kappara» = true ∧
     inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 11).take 9 = ["עַל", "הָאָרֶץ", "אֵין", "כְּתִיב", "כָּאן", "אֶלָּא", "וַיֵּשְׁבוּ", "אִתּוֹ", "לָאָרֶץ."]) ∧
    (nearGround g n = true ↔ g = false ∧ n = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases g <;> cases n <;> decide

theorem consequence (s w : Bool) :
    (participant «book-of-job» = true) ∧
    ((inPassage «rebbi-crispus» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «bar-kappara» = true ∧
     inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 71).take 6 = ["שֶׁיְּהֵא", "נוֹעֵר", "בַּלַּיְלָה", "וְנִזְכַּר", "שֶׁהוּא", "אָבֵל."]) ∧
    (reminded s w = true ↔ s = true ∧ w = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> cases w <;> decide

end Talmud.OverturnedBedsOfMourners
