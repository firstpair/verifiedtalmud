import VerifiedTalmud.Catalog
/-! 3:3:8–9. The flags mark need and inability; Rebbi Ḥuna reports that such a person should walk from place to place. Mar Uqban, whom Rebbi Ḥuna also cites, is taken as Mar Ukva. The first flag marks the time before agricultural work stopped in the Sabbatical year, the second removing dung from the corral in the manner of manuring. The question is left open here; the claim records only its scope. -/
namespace Talmud.WalkingToRelieveOneself
open Catalog

def paragraph8 : List String := ["רִבִּי", "חוּנָה", "בְשֵׁם", "רַב", "נַחְמָּן", "בַּר", "יַעֲקֹב", "הָהֵן", "דַּאֲזַל", "לֵיהּ", "לְצוֹרְכָה", "וְלָא", "מִיתְעֲנֵי", "יֵיזִל", "מִן", "אָתָר", "לְאָתָר", "וְהוּא", "מִתְעֲנֵי.", "רִבִּי", "הוּנָא", "בְשֵׁם", "מַר", "עוּקְבָּן", "חַפְרִיתָה", "עִיקָּר", "טָב", "לִמְעֵיהּ."]
def paragraph9 : List String := ["רִבִּי", "חִיָיא", "בַּר", "בָּא", "שָׁאַל", "עַד", "שֶׁלֹּא", "פָּסְקוּ", "עוֹבְדֵי", "עֲֲבוֹדָה", "מַהוּ", "שֶׁיְּהֵא", "מוּתָּר", "לְהוֹצִיא", "מִן", "הַסַּהַר", "וְלִיתֵּן", "לְתוֹךְ", "שָׂדֵהוּ", "כְּדֶרֶךְ", "הַמְּזַבְּלִין."]

def words : List String := paragraph8 ++ paragraph9
abbrev shouldWalk (needsToGo cannot : Bool) := needsToGo && cannot
abbrev askedCase (beforeWorkersStopped likeManuring : Bool) := beforeWorkersStopped && likeManuring

def inPassage (p : Person) : Bool :=
  if p = «rebbi-huna» then decide ((words.drop 0).take 3 = ["רִבִּי", "חוּנָה", "בְשֵׁם"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 3).take 4 = ["רַב", "נַחְמָּן", "בַּר", "יַעֲקֹב"]) else
  if p = «mar-ukva» then decide ((words.drop 22).take 2 = ["מַר", "עוּקְבָּן"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 28).take 4 = ["רִבִּי", "חִיָיא", "בַּר", "בָּא"]) else
  false

theorem textualCase (c n : Bool) :
    (inPassage «rebbi-huna» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «mar-ukva» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 13).take 4 = ["יֵיזִל", "מִן", "אָתָר", "לְאָתָר"]) ∧
    (shouldWalk true true = true ∧ shouldWalk false c = false ∧ shouldWalk n false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases n <;> decide

theorem consequence (m b : Bool) :
    (inPassage «rebbi-huna» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «mar-ukva» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 33).take 5 = ["עַד", "שֶׁלֹּא", "פָּסְקוּ", "עוֹבְדֵי", "עֲֲבוֹדָה"]) ∧
    (askedCase true true = true ∧ askedCase false m = false ∧ askedCase b false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases b <;> decide

end Talmud.WalkingToRelieveOneself
