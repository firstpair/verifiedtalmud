import VerifiedTalmud.Catalog
/-! 3:12:5. The first flag marks willing adultery, the second relations by force or error. They are disqualified from eating teruma. The flags are as before. Relations by force disqualify like adultery. Rabbi Yose in the Jerusalem Talmud is taken to be Rabbi Yose bar Zevida by convention. -/
namespace Talmud.ExchangedBridesFromPriestlyFamilies
open Catalog

def words : List String := ["אִם", "הָיוּ", "כוֹהֲנוֹת", "נִפְסְלוּ", "מִן", "הַכְּהוּנָּה.", "אָמַר", "רִבִּי", "יוֹסֵי.", "זֹאת", "אוֹמֶרֶת", "שֶׁהָאוֹנְסִין", "פּוֹסְלִין", "בִּכְהוּנָּה", "כְאֵשֶׁת", "אִישׁ."]

abbrev disqualified (adultery rape : Bool) : Bool := adultery || rape

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 6).take 3 = ["אָמַר", "רִבִּי", "יוֹסֵי."]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 0).take 6 = ["אִם", "הָיוּ", "כוֹהֲנוֹת", "נִפְסְלוּ", "מִן", "הַכְּהוּנָּה."]) ∧
    (disqualified true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 9).take 7 = ["זֹאת", "אוֹמֶרֶת", "שֶׁהָאוֹנְסִין", "פּוֹסְלִין", "בִּכְהוּנָּה", "כְאֵשֶׁת", "אִישׁ."]) ∧
    (disqualified a true = true ∧ disqualified false false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ExchangedBridesFromPriestlyFamilies
