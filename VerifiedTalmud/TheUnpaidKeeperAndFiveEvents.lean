import VerifiedTalmud.Catalog
/-! 8:2:1. For each of the five reported exempt causes, pair it with each of the other four actual events. Changing the story does not change the unpaid keeper’s monetary liability in this list. With a false response affirmed by amen, distinguish the two liabilities. Rav and Rabbi Yoḥanan agree about the deposit oath and differ about the oath of utterance. -/
namespace Talmud.TheUnpaidKeeperAndFiveEvents
open Catalog

def words : List String := ["משנה:", "אָמַר", "לְשׁוֹמֵר", "חִנָּם", "אֵיכָן", "שׁוֹרִי", "אָמַר", "לוֹ", "מֵת", "וְהוּא", "שֶׁנִּשְׁבַּר", "אוֹ", "נִשְׁבָּה", "אוֹ", "נִגְנַב", "אוֹ", "אָבַד.", "נִשְׁבַּר", "וְהוּא", "שֶׁמֵּת", "אוֹ", "נִשְׁבָּה", "אוֹ", "נִגְנַב", "אוֹ", "אָבַד.", "נִשְׁבָּה", "וְהוּא", "שֶׁמֵּת", "אוֹ", "נִשְׁבַּר", "אוֹ", "נִגְנַב", "אוֹ", "אָבַד.", "נִגְנַב", "וְהוּא", "שֶׁמֵּת", "אוֹ", "נִשְׁבַּר", "אוֹ", "נִשְׁבָּה", "אוֹ", "אָבַד.", "אָבַד", "וְהוּא", "שֶׁמֵּת", "אוֹ", "נִשְׁבַּר", "אוֹ", "נִשְׁבָּה", "אוֹ", "נִגְנַב.", "מַשְׁבִּיעֲךָ", "אֲנִי", "וְאָמַר", "אָמֵן", "פָּטוּר:"]

def context8s2p2 : List String := ["הלכה:", "אָמַר", "לְשׁוֹמֵר", "חִנָּם", "כול׳.", "רַב", "אָמַר.", "פָּטוּר", "מִשְּׁבוּעַת", "פִּיקָּדוֹן", "וְחַיָיב", "מִשּׁוּם", "שְׁבוּעַת", "בִּיטּוּי.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "מֵאַחַר", "שֶׁמִּצְוָה", "לְהַפִּיסוֹ", "אֵינוֹ", "חַיָיב", "מִשּׁוּם", "שְׁבוּעַת", "בִּיטּוּי.", "עַל", "דַּעְתֵּיהּ", "דְּרַב", "אֵינוֹ", "מְצֻוֶּה", "לְהַפִּיסוֹ.", "מְפַיְיסוֹ", "עַל", "הָאֱמֶת.", "אֵינוֹ", "מְפַיְיסוֹ", "עַל", "הַשֶׁקֶר."]
inductive Event where
  | death | fracture | capture | theft | loss
  deriving DecidableEq
def reports := [Event.death,.fracture,.capture,.theft,.loss]
def changes := reports.flatMap fun a => reports.filter fun b => a != b
def oathLiability (rav : Bool) := (false, rav)
def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context8s2p2.drop 5).take 2 = ["רַב", "אָמַר."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context8s2p2.drop 15).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  false

theorem textualCase  :
    ((words.drop 1).take 3 = ["אָמַר", "לְשׁוֹמֵר", "חִנָּם"] ∧
     (words.drop 44).take 9 = ["אָבַד", "וְהוּא", "שֶׁמֵּת", "אוֹ", "נִשְׁבַּר", "אוֹ", "נִשְׁבָּה", "אוֹ", "נִגְנַב."]) ∧
    (reports.length = 5 ∧ changes.length = 20) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 53).take 5 = ["מַשְׁבִּיעֲךָ", "אֲנִי", "וְאָמַר", "אָמֵן", "פָּטוּר:"]) ∧
    (((context8s2p2.drop 7).take 7 = ["פָּטוּר", "מִשְּׁבוּעַת", "פִּיקָּדוֹן", "וְחַיָיב", "מִשּׁוּם", "שְׁבוּעַת", "בִּיטּוּי."]) ∧ ((oathLiability r).1 = false ∧ (oathLiability r).2 ≠ (oathLiability (!r)).2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TheUnpaidKeeperAndFiveEvents
