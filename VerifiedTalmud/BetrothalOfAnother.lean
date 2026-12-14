import VerifiedTalmud.Catalog
/-! 10:5:4. The flags record whether the woman is married and whether she is forbidden to the man as an incest relation. Only once she leaves her husband’s house may she be with another, so betrothal of a married woman is void whatever the second flag. The same definition: the word “another” excludes the list of incest relations, so betrothal of a forbidden relation is void whether or not she is married. -/
namespace Talmud.BetrothalOfAnother
open Catalog

def words : List String := ["וּמְנַיִין", "שֶׁאֵין", "קִידּוּשִׁין", "תּוֹפְסִין", "בְּאֵשֶׁת", "אִישׁ.", "רִבִּי", "אִימִּי", "בְשֵׁם", "רִבִּי", "יַנַּאי.", "וְיָצְאָה", "מִבֵּיתוֹ", "וְהָלְכָה", "וְהָיְתָה", "לְאִישׁ", "אַחֵר.", "כְּשֶׁתֵּצֵא", "מִבֵּיתוֹ", "יְהֵא", "לָהּ", "הֲוָיָה", "אֶצֶל", "אַחֵר.", "וּמְנַיִין", "שֶׁאֵין", "קִידּוּשִׁין", "תּוֹפְסִין", "בְּכָל", "הָעֲרָיוֹת.", "רִבִּי", "תַנְחוּמָא", "בְשֵׁם", "רַב", "הוּנָא.", "וְיָצְאָה", "מִבֵּיתוֹ", "וְהָלְכָה", "וְהָיְתָה", "לְאִישׁ", "אַחֵר.", "וּמַה", "תַּלְמוּד", "לוֹמַר", "אַחֵר.", "פְּרָט", "לְפָרָשַׁת", "עֲרָיוֹת."]

abbrev betrothalTakes (married forbidden : Bool) := !married && !forbidden

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 6).take 2 = ["רִבִּי", "אִימִּי"]) else
  if p = «rabbi-yannai» then decide ((words.drop 9).take 2 = ["רִבִּי", "יַנַּאי."]) else
  if p = «rabbi-tanhuma-b-abba» then decide ((words.drop 30).take 2 = ["רִבִּי", "תַנְחוּמָא"]) else
  if p = «rav-huna» then decide ((words.drop 33).take 2 = ["רַב", "הוּנָא."]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-tanhuma-b-abba» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 17).take 7 = ["כְּשֶׁתֵּצֵא", "מִבֵּיתוֹ", "יְהֵא", "לָהּ", "הֲוָיָה", "אֶצֶל", "אַחֵר."]) ∧
    (betrothalTakes true f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (m f : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-tanhuma-b-abba» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 41).take 7 = ["וּמַה", "תַּלְמוּד", "לוֹמַר", "אַחֵר.", "פְּרָט", "לְפָרָשַׁת", "עֲרָיוֹת."]) ∧
    (betrothalTakes m true = false ∧ (betrothalTakes m f = true ↔ m = false ∧ f = false)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases f <;> decide

end Talmud.BetrothalOfAnother
