import VerifiedTalmud.Catalog
/-! 6:1:10. Model the scope of his explanation on the fine reading. Leave the independent legal reading open. Track when the explanation applies. Do not assume every informed lessee actually redeems the land. -/
namespace Talmud.RedemptionAndTheFineForLeasing
open Catalog

def words : List String := ["מָאן", "דְּאָמַר", "תָּפְשָׂה", "נִיחָא.", "מָאן", "דְּאָמַר", "קָנְסוּ", "בְיָדוֹ", "אָמַר", "רִבִּי", "יוֹחָנָן", "מִן", "הַמַּסִּיקִין", "שָׁנוּ", "מִתּוֹךְ", "שֶׁאַתְּ", "אוֹמֵר", "לוֹ", "כֵן", "אַף", "הוּא", "דּוֹחֵק", "עַצְמוֹ", "וּפוֹדֶה", "אוֹתָהּ."]

abbrev inScope (fineReading oppressor : Bool) := fineReading && oppressor
abbrev incentive (fineReading oppressor informed : Bool) := inScope fineReading oppressor && informed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 9).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 4 = ["מָאן", "דְּאָמַר", "קָנְסוּ", "בְיָדוֹ"] ∧
     (words.drop 8).take 6 = ["אָמַר", "רִבִּי", "יוֹחָנָן", "מִן", "הַמַּסִּיקִין", "שָׁנוּ"]) ∧
    (inScope true o = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (f o : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 14).take 11 = ["מִתּוֹךְ", "שֶׁאַתְּ", "אוֹמֵר", "לוֹ", "כֵן", "אַף", "הוּא", "דּוֹחֵק", "עַצְמוֹ", "וּפוֹדֶה", "אוֹתָהּ."]) ∧
    (incentive f o true ≠ incentive f o false ↔ f = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases o <;> decide

end Talmud.RedemptionAndTheFineForLeasing
