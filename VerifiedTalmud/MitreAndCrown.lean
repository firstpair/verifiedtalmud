import VerifiedTalmud.Catalog
/-! 9:15:7. The authority that permitted the later ones permitted the earlier ones as well. The removal of the mitre and of the crown go together. The exilarch is not named. -/
namespace Talmud.MitreAndCrown
open Catalog

def words : List String := ["מִי", "מַתִּיר", "אֶת", "הָרִאשׁוֹנוֹת.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "מִי", "שֶׁהוּא", "מַתִיר", "אֶת", "אֵילּוּ", "הוּא", "מַתִיר", "אֶת", "אֵילּוּ.", "כְּהָדָא", "רֵישׁ", "גָּלוּתָא", "שָׁלַח", "שָׁאַל", "לְרַב", "חִסְדַּאי.", "מָהוּ", "הָדֵין", "דִּכְתִיב", "כֹה", "אָמַר", "יי", "הָסִיר", "הַמִּצְנֶפֶת", "וְהָרִים", "הָעֲטָרָה.", "אָמַר", "לֵיהּ.", "הוּסְּרָה", "הַמִּצְנֶפֶת", "הוּרְמָה", "הָעֲטָרָה.", "שֶׁמַע", "רִבִּי", "יוֹחָנָן", "וְאָמַר.", "הוּא", "חֶסֶר", "וּמִילּוֹי", "חֶסֶר."]

abbrev permitted (laterPermitted sameAuthority : Bool) : Bool := laterPermitted && sameAuthority
abbrev tied (mitreRemoved crownRemoved : Bool) : Bool := mitreRemoved == crownRemoved

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 5).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן."]) else
  if p = «rav-chisda» then decide ((words.drop 23).take 2 = ["לְרַב", "חִסְדַּאי."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 42).take 3 = ["רִבִּי", "יוֹחָנָן", "וְאָמַר."]) else
  false

theorem textualCase  :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 9 = ["מִי", "שֶׁהוּא", "מַתִיר", "אֶת", "אֵילּוּ", "הוּא", "מַתִיר", "אֶת", "אֵילּוּ."]) ∧
    (permitted true true = true ∧ permitted false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m c : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 37).take 4 = ["הוּסְּרָה", "הַמִּצְנֶפֶת", "הוּרְמָה", "הָעֲטָרָה."]) ∧
    (tied m c = true ↔ m = c) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases c <;> decide

end Talmud.MitreAndCrown
