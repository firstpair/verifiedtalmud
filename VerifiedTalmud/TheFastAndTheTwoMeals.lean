import VerifiedTalmud.Catalog
/-! 8:3:11–12, 8:3:35. Match the flask of water to the day of the fast and the uncovered wine to its eve. The first account reports holding the flask. No inference about drinking it or about a cause of illness follows. Use 1 for a serving, 2 for the disclosure and 3 for the reported outcome. The shared ending describes the order of events alone. No medical or causal claim is made. -/
namespace Talmud.TheFastAndTheTwoMeals
open Catalog

def paragraph11 : List String := ["מַעֲשֶׂה", "בְּחָסִיד", "אֶחָד", "שֶׁהָיָה", "מְגַלְגֵּל", "בְּגִילּוּי", "יַיִן.", "פַּעַם", "אַחַת", "לָקָת", "בְדַלֶּקֶת.", "וְרָאוּ", "אוֹתוֹ", "יוֹשֵׁב", "וְדוֹרֵשׁ", "בְּיוֹם", "הַכִּיפּוּרִים", "וּצְלוּחִית", "שֶׁל", "מַיִם", "בְּיָדוֹ."]
def paragraph12 : List String := ["חַד", "בַּר", "נַשׁ", "אִיגְלִי", "לֵיהּ", "גֶּרֶב", "דַחֲמַר.", "אָזַל", "בַּעֲרוּבָת", "צוֹמָא", "רַבָּא", "לְמִישְׁפְּכִינֵיהּ.", "חָמְתֵיהּ", "חַד", "אָמַר", "לֵיהּ", "הֲבֵיהּ", "לִי", "נִישְׁתַּיָיה.", "אָמַר", "לֵיהּ", "לָאו", "מִגְלֵי", "הוּא.", "אָמַר", "לֵיהּ", "הֲבֵיהּ", "לִי", "וּמָרֵיהּ", "דְּצוֹמָא", "לִיקוּם.", "לָא", "אַסְפָּק", "מִישְׁתֵּי", "עַד", "דְּאִיתְחַלְחַל."]
def paragraph35 : List String := ["חַד", "בַּר", "נַשׁ", "הֲוָה", "סְנֵי", "קוּפָּד", "דְּאִימֶּר.", "חַד", "זְמָן", "הֲוָה", "אָכִיל", "קוּפָּד", "עָבַר", "חַד", "וְאָמַר", "לֵיהּ", "דְּאִימֶּר", "הוּא", "וְאִיתְכַּלְעַס", "וּמִית.", "חֲמָרַיָה", "שָׁרוֹן", "בְּפוֹנְדָּקִיָּה", "אָמְרִין", "לוֹ", "הָבוּ", "לָן", "טְלוֹפְחִין", "וִיהָבוּן.", "אָמְרִין", "לוֹן", "הָבוּ", "לָן", "תִּנְיָן", "וִיהָבוּן.", "אָמְרִין", "לוֹן", "קַדְמִיָין", "הֲווֹן", "טָבִין", "מַה", "אִילֵּין.", "אָמְרִין", "לוֹן", "שִׁזְרָתֵיהּ", "דְּחִיוִי", "אַשְׁכַּחְנַן", "בְּהוֹן", "וְאִיתְכַּלְעַסוּן", "וּמִיתוּן."]
def words : List String := paragraph11 ++ paragraph12 ++ paragraph35

inductive Day where
  | eve | fast
  deriving DecidableEq
inductive Item where
  | water | wine | meat | lentils
  deriving DecidableEq
def drink : Day → Item
  | .eve => .wine
  | .fast => .water
def narrative (i : Item) : List Nat :=
  match i with
  | .meat => [1,2,3]
  | .lentils => [1,1,2,3]
  | _ => []

theorem twoVessels (d e : Day) :
    ((words.drop 7).take 4 = ["פַּעַם", "אַחַת", "לָקָת", "בְדַלֶּקֶת."] ∧
     (words.drop 15).take 6 = ["בְּיוֹם", "הַכִּיפּוּרִים", "וּצְלוּחִית", "שֶׁל", "מַיִם", "בְּיָדוֹ."] ∧
     (words.drop 28).take 5 = ["אָזַל", "בַּעֲרוּבָת", "צוֹמָא", "רַבָּא", "לְמִישְׁפְּכִינֵיהּ."] ∧
     (words.drop 52).take 5 = ["לָא", "אַסְפָּק", "מִישְׁתֵּי", "עַד", "דְּאִיתְחַלְחַל."]) ∧
    ((drink d = .wine ↔ d = .eve) ∧ (drink d = drink e ↔ d = e)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases e <;> decide

theorem reportsDuringMeals :
    ((words.drop 64).take 13 = ["חַד", "זְמָן", "הֲוָה", "אָכִיל", "קוּפָּד", "עָבַר", "חַד", "וְאָמַר", "לֵיהּ", "דְּאִימֶּר", "הוּא", "וְאִיתְכַּלְעַס", "וּמִית."] ∧
     (words.drop 88).take 4 = ["הָבוּ", "לָן", "תִּנְיָן", "וִיהָבוּן."] ∧
     (words.drop 101).take 6 = ["שִׁזְרָתֵיהּ", "דְּחִיוִי", "אַשְׁכַּחְנַן", "בְּהוֹן", "וְאִיתְכַּלְעַסוּן", "וּמִיתוּן."]) ∧
    ((narrative .lentils).drop 1 = narrative .meat ∧ (narrative .lentils).length = (narrative .meat).length + 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheFastAndTheTwoMeals
