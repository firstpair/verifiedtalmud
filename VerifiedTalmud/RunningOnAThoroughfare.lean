import VerifiedTalmud.Catalog
import VerifiedTalmud.RunnerException
/-! 3:7:1. Assume mutual harm on the public way. Classify only the instances expressly included in the exemption. The case of two walkers is outside this enumeration. The continuation identifies Yose the Babylonian, Yose ben Yehuda and Yose the Small. Contrast the mishna’s zero charge with the earlier model for harm caused by a runner, which exempts the Sabbath-eve twilight cases. Count equally weighted incidents. -/
namespace Talmud.RunningOnAThoroughfare
open Catalog

def words : List String := ["משנה:", "שְׁנַיִם", "שֶׁהָיוּ", "מְהַלְּכִין", "בִּרְשׁוּת", "הָרַבִּים", "אֶחָד", "רָץ", "וְאֶחָד", "מְהַלֵּךְ", "אוֹ", "שֶׁהָיוּ", "שְׁנֵיהֶן", "רָצִין", "וְהִזִּיקוּ", "זֶה", "אֶת", "זֶה", "שְׁנֵיהֶן", "פְּטוּרִין."]
def context3s7p2 : List String := ["הלכה:", "שְׁנַיִם", "שֶׁהָיוּ", "מְהַלְּכִין", "כול׳.", "יוֹסֵי", "הַבַּבְלִי", "אוֹמֵר.", "הָיָה", "רָץ", "בִּרְשׁוּת", "הָרַבִּים", "וְהִזִּיק", "חַיָיב.", "שֶׁשִּׁינָּה", "הַמִּנְהָג.", "הָיָה", "עֶרֶב", "שַׁבָּת", "בֵּין", "הַשְּׁמָשׁוֹת", "פָּטוּר.", "אָמְרֵי.", "הוּא", "יוֹסֵי", "הַבַּבְלִי", "הוּא", "יוֹסֵי", "בֶּן", "יְהוּדָה", "הוּא", "יוֹסֵי", "קָטֹנְתָה.", "וְלָמָּה", "נִקְרָא", "שְׁמוֹ", "קָטוֹנְתָה.", "שֶׁהָיָה", "קְטָן", "חֲסִידִים."]


def mutualCase (runsA runsB : Bool) :=
  (runsA && !runsB) || (runsB && !runsA) || (runsA && runsB)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yosei-the-small» then decide ((context3s7p2.drop 30).take 3 = ["הוּא", "יוֹסֵי", "קָטֹנְתָה."]) else
  false

theorem interchangingTravelers (a b : Bool) :
    ((words.drop 6).take 14 = ["אֶחָד", "רָץ", "וְאֶחָד", "מְהַלֵּךְ", "אוֹ", "שֶׁהָיוּ", "שְׁנֵיהֶן", "רָצִין", "וְהִזִּיקוּ", "זֶה", "אֶת", "זֶה", "שְׁנֵיהֶן", "פְּטוּרִין."]) ∧
    (mutualCase a b = mutualCase b a ∧ (mutualCase a b = true ↔ a = true ∨ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem threeNames (f t : Nat) :
    (inPassage «rabbi-yosei-the-small» = true ∧
     (context3s7p2.drop 5).take 3 = ["יוֹסֵי", "הַבַּבְלִי", "אוֹמֵר."] ∧
     (context3s7p2.drop 26).take 4 = ["הוּא", "יוֹסֵי", "בֶּן", "יְהוּדָה"] ∧
     (context3s7p2.drop 16).take 6 = ["הָיָה", "עֶרֶב", "שַׁבָּת", "בֵּין", "הַשְּׁמָשׁוֹת", "פָּטוּר."] ∧
     (words.drop 6).take 4 = ["אֶחָד", "רָץ", "וְאֶחָד", "מְהַלֵּךְ"] ∧
     (words.drop 14).take 6 = ["וְהִזִּיקוּ", "זֶה", "אֶת", "זֶה", "שְׁנֵיהֶן", "פְּטוּרִין."]) ∧
    (f ≤ t → (RunnerException.amount «rabbi-yosei-the-small» t f = 0 ↔ f = t)) := by
  refine ⟨by decide, ?_⟩
  simp [RunnerException.amount] <;> omega

end Talmud.RunningOnAThoroughfare
