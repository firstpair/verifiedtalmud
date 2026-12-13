import VerifiedTalmud.Catalog
/-! 5:1:2. Compare the returning traveler in Rabbi Yirmeya’s report from Rabbi Abba with the distressed person in the tradition involving Rabbi Yoḥanan. Taken together, the two restrictions leave only the case with neither impediment. Compared with the traveler rule alone, adding distress changes the classification exactly for a distressed person who is not just returning from a journey. -/
namespace Talmud.TwoRestrictionsOnPrayer
open Catalog

def words : List String := ["הלכה:", "רִבִּי", "יִרְמְיָה", "בְּשֵׁם", "רִבִּי", "אַבָּא", "הַבָּא", "מִן", "הַדֶּרֶךְ", "אָסוּר", "לְהִתְפַּלֵּל.", "וּמַה", "טַעַם", "לָכֵן", "שִׁמְעִי", "נָא", "זֹאת", "עֲנִיָּיה", "וּשְׁכוּרַת", "וְלֹא", "מִיָּיִן.", "רִבִּי", "זְרִיקָן", "רִבִּי", "יוֹחָנָן", "בְּשֵׁם", "רִבִּי", "אֱלִיעֶזֶר", "בְּנוֹ", "שֶׁל", "רִבִּי", "יוֹסֵי", "הַגָּלִילִי", "הַמֵּיצַר", "אָסוּר", "לְהִתְפַּלֵּל", "לֹא", "מִסְתַּבְּרָא", "אֶלָּא", "מִן", "הָדֵין", "קָרְיָין", "לָכֵן", "שִׁמְעִי", "נָא", "זֹאת", "עֲנִיָּיה", "וּשְׁכוּרַת", "וְלֹא", "מִיָּיִן."]

def barred (returning distressed : Bool) := returning || distressed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 1).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  if p = «rabbi-abba» then decide ((words.drop 4).take 2 = ["רִבִּי", "אַבָּא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 23).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  false

theorem textualCase (r d : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 5 = ["הַבָּא", "מִן", "הַדֶּרֶךְ", "אָסוּר", "לְהִתְפַּלֵּל."] ∧
     (words.drop 33).take 3 = ["הַמֵּיצַר", "אָסוּר", "לְהִתְפַּלֵּל"]) ∧
    (barred r d = false ↔ r = false ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases d <;> decide

theorem consequence (r d : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 5 = ["הַבָּא", "מִן", "הַדֶּרֶךְ", "אָסוּר", "לְהִתְפַּלֵּל."] ∧
     (words.drop 33).take 3 = ["הַמֵּיצַר", "אָסוּר", "לְהִתְפַּלֵּל"]) ∧
    (barred r d ≠ r ↔ r = false ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases d <;> decide

end Talmud.TwoRestrictionsOnPrayer
