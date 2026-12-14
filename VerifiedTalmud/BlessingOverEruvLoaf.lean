import VerifiedTalmud.Catalog
/-! 6:7:4. The flag marks the loaf that already served for the eruv. Only the prior commandment distinguishes loaves in the model. -/
namespace Talmud.BlessingOverEruvLoaf
open Catalog

def words : List String := ["רִבִּי", "יוֹסֵה", "מֵיקַל", "לְהַהוּא", "דְאָמְרָהּ.", "עִיגּוּל", "הוּא", "דְּרַב.", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן", "מְבָרֵךְ", "עֲלוֹי", "בְלֵילֵי", "שׁוּבְתָא.", "לוֹמַר", "שֶׁנַּעֲשֶׂה", "בוֹ", "מִצְוָה."]

abbrev preferred (usedForMitzvah : Bool) := usedForMitzvah

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 9).take 3 = ["יוֹסֵי", "בֵּירִבִּי", "בּוּן"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 12).take 4 = ["מְבָרֵךְ", "עֲלוֹי", "בְלֵילֵי", "שׁוּבְתָא."]) ∧
    (preferred u = true ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 16).take 4 = ["לוֹמַר", "שֶׁנַּעֲשֶׂה", "בוֹ", "מִצְוָה."]) ∧
    (preferred a = preferred b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.BlessingOverEruvLoaf
