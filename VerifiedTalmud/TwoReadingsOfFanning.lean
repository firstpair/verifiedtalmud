import VerifiedTalmud.Catalog
/-! 6:4:3. Use the actual word lists. Count the vowel under the initial vav as a separate character. Precisely the letter after that pair changes from lamed to nun. Dispatch on the spelling itself at the later occurrences. The quotations differ although both readings refer to fanning. The distinction between a human agent and wind in the mishna is independent of this spelling variation. -/
namespace Talmud.TwoReadingsOfFanning
open Catalog

def words : List String := ["אִית", "תַּנָּיֵי", "תַנֵּי.", "וְלִיבָּה.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "וְנִיבָּה.", "מָאן", "דָּמַר.", "וְלִיבָּה.", "דִּכְתִיב", "בְּלַבַּת", "אֵשׁ.", "מָאן", "דָּמַר.", "וְנִיבָּה.", "וְהָיָה", "בְלִיבִּי", "כְאֵשׁ", "בּוֹעֶרֶת."]
def context6s4p1 : List String := ["משנה:", "הַשּׁוֹלֵחַ", "אֶת", "הַבְּעֵירָה", "בְּיַד", "חֵרֵשׁ", "שׁוֹטֶה", "וְקָטָן", "פָּטוּר", "בְּדִינֵי", "אָדָם", "וְחַיָיב", "בְּדִינֵי", "שָׁמַיִם.", "שִׁילְּחָהּ", "בְּיַד", "פִּיקֵּחַ", "הַפִּיקֵּחַ", "חַיָיב.", "אֶחָד", "הֵבִיא", "אֶת", "הָאֵשׁ", "וְאֶחָד", "הֵבִיא", "אֶת", "הָעֵצִים", "הַמֵּבִיא", "אֶת", "הָעֵצִים", "חַיָיב.", "אֶחָד", "הֵבִיא", "אֶת", "הָעֵצִים", "וְאֶחָד", "הֵבִיא", "אֶת", "הָאוּר", "הַמֵּבִיא", "אֶת", "הָאוּר", "חַיָיב.", "בָּא", "אַחֵר", "וְלִיבָּה", "הַמְלַבֶּה", "חַיָיב.", "לִיבָּהוּ", "הָרוּחַ", "הֲרֵי", "כוּלָּן", "פְּטוּרִין."]


def spelling (i : Nat) := (words[i]?.getD "").toList
def passage (reading : Nat) : Option (List String) :=
  if words[reading]? = words[3]? then some ((words.drop 12).take 2)
  else if words[reading]? = words[7]? then some ((words.drop 17).take 4)
  else none

theorem oneLetter :
    ((context6s4p1.drop 43).take 5 = ["בָּא", "אַחֵר", "וְלִיבָּה", "הַמְלַבֶּה", "חַיָיב."] ∧
     (words.drop 0).take 8 = ["אִית", "תַּנָּיֵי", "תַנֵּי.", "וְלִיבָּה.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "וְנִיבָּה."]) ∧
    ((spelling 3).take 2 = (spelling 7).take 2 ∧ (spelling 3)[2]? = some 'ל' ∧ (spelling 7)[2]? = some 'נ' ∧ (spelling 3).drop 3 = (spelling 7).drop 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem repeatedReadings :
    ((context6s4p1.drop 43).take 5 = ["בָּא", "אַחֵר", "וְלִיבָּה", "הַמְלַבֶּה", "חַיָיב."] ∧
     (context6s4p1.drop 48).take 5 = ["לִיבָּהוּ", "הָרוּחַ", "הֲרֵי", "כוּלָּן", "פְּטוּרִין."] ∧
     (words.drop 10).take 4 = ["וְלִיבָּה.", "דִּכְתִיב", "בְּלַבַּת", "אֵשׁ."] ∧
     (words.drop 16).take 5 = ["וְנִיבָּה.", "וְהָיָה", "בְלִיבִּי", "כְאֵשׁ", "בּוֹעֶרֶת."]) ∧
    (passage 10 = passage 3 ∧ passage 16 = passage 7 ∧ passage 3 ≠ passage 7 ∧ spelling 3 = (context6s4p1[45]?.getD "").toList ++ ['.']) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoReadingsOfFanning
