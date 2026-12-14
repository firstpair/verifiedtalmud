import VerifiedTalmud.Catalog
/-! 3:7:2–3. The betrothal meal stands beside the two duties whose neglect carries excision, the Passover offering and circumcision. The flag records whether his son has been circumcised. -/
namespace Talmud.PeaceComparedToTwoDuties
open Catalog

def paragraph2 : List String := ["הלכה:", "אָמַר", "רִבִּי", "יוֹסֵה", "בֵּירִבִּי", "בּוּן.", "בּוֹא", "וּרְאֵה", "מַה", "גָדוֹל", "הוּא", "הַשָּׁלוֹם", "שֶׁהוּקָּשׁ", "לִשְׁנֵי", "דְבָרִים", "שֶׁחַיָיבִין", "עֲלֵיהֶן", "כָּרֵת."]
def paragraph3 : List String := ["מִילַת", "בְּנוֹ", "וּשְׁחִיטַת", "פִּסְחוֹ", "מִי", "קוֹדֵם.", "אָמַר", "רִבִּי", "פִינְחָס.", "מִן", "מַה", "דִּכְתִיב", "הִמּוֹל", "לוֹ", "כָל", "זָכָר", "וְאָז", "יִקְרַב", "לַעֲשׂוֹתוֹ.", "הָדָא", "אָמְרָה", "שֶׁמִּילַת", "בְּנוֹ", "קוֹדֶמֶת", "לִשְׁחִיטַת", "פִּיסְחוֹ."]

def words : List String := paragraph2 ++ paragraph3
abbrev mayOffer (sonCircumcised : Bool) := sonCircumcised

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 2).take 3 = ["רִבִּי", "יוֹסֵה", "בֵּירִבִּי"]) else
  if p = «rabbi-pinchas» then decide ((words.drop 25).take 2 = ["רִבִּי", "פִינְחָס."]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rabbi-pinchas» = true ∧
     (words.drop 12).take 5 = ["שֶׁהוּקָּשׁ", "לִשְׁנֵי", "דְבָרִים", "שֶׁחַיָיבִין", "עֲלֵיהֶן"]) ∧
    (k = 2 → k + 1 = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (c : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rabbi-pinchas» = true ∧
     (words.drop 39).take 4 = ["שֶׁמִּילַת", "בְּנוֹ", "קוֹדֶמֶת", "לִשְׁחִיטַת"]) ∧
    (mayOffer c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.PeaceComparedToTwoDuties
