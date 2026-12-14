import VerifiedTalmud.Catalog
/-! 1:2:1–2. Four acts are listed for each day: the blood, the incense, the lamps, and the head and legs. The second flag records the difficulty that one who is sprinkled is impure until evening. The answer is that he was sprinkled after he had brought his offerings. -/
namespace Talmud.SevenDaysOfService
open Catalog

def paragraph1 : List String := ["משנה:", "כָּל", "שִׁבְעַת", "הַיָּמִים", "הוּא", "זוֹרֵק", "אֶת", "הַדָּם", "וּמַקְטִיר", "אֶת", "הַקְּטוֹרֶת", "וּמֵטִיב", "אֶת", "הַנֵּרוֹת", "וּמַקְרִיב", "אֶת", "הָרֹאשׁ", "וְאֶת", "הָרַגְלַיִם.", "וּשְׁאָר", "כָּל", "הַיָּמִים", "אִם", "רָצָה", "לְהַקְרִיב", "מַקְרִיב", "שֶׁכֹּהֵן", "גָּדוֹל", "מַקְרִיב", "חֵלֶק", "בָּרֹאשׁ", "וְנוֹטֵל", "חֵלֶק", "בָּרֹאשׁ:"]
def paragraph2 : List String := ["הלכה:", "וְאֵינוֹ", "טָמֵא", "מִשּׁוּם", "הַזָּיָיתוֹ.", "אָמַר", "רִבִּי", "יוֹסֵה", "בֵּירִבִּי", "בּוּן.", "מִשֶּׁהָיָה", "מַקְרִיב", "קָרְבְּנוֹתָיו", "הָיוּ", "מַזִּין", "עָלָיו."]

def words : List String := paragraph1 ++ paragraph2
abbrev services (days perDay : Nat) : Nat := days * perDay
abbrev fitToServe (sprinkledBeforeService impureUntilEvening : Bool) := !(sprinkledBeforeService && impureUntilEvening)

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 40).take 4 = ["רִבִּי", "יוֹסֵה", "בֵּירִבִּי", "בּוּן."]) else
  false

theorem textualCase  :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 1).take 7 = ["כָּל", "שִׁבְעַת", "הַיָּמִים", "הוּא", "זוֹרֵק", "אֶת", "הַדָּם"]) ∧
    (services 7 4 = 28) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 44).take 5 = ["מִשֶּׁהָיָה", "מַקְרִיב", "קָרְבְּנוֹתָיו", "הָיוּ", "מַזִּין"]) ∧
    (fitToServe b true = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.SevenDaysOfService
