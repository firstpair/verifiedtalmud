import VerifiedTalmud.Catalog
/-! 130a:9. Act 0 is cutting wood on Shabbat for charcoal to forge a circumcision knife, act 1 eating poultry with milk. In Rabbi Eliezer’s locale act 0 was done. ר״א here continues the mishna’s “and further Rabbi Eliezer said”, so he is Rabbi Eliezer ben Hyrcanus. The acts are as above. In Rabbi Yosei HaGelili’s locale they ate poultry with milk; the model records only the leniency the baraita reports for each place. -/
namespace Talmud.CharcoalAndPoultryInTheirPlaces
open Catalog

def words : List String := ["ועוד", "אמר", "ר\"א:", "ת\"ר", "במקומו", "של", "ר\"א", "היו", "כורתין", "עצים", "לעשות", "פחמין", "לעשות", "ברזל", "בשבת", "במקומו", "של", "ר'", "יוסי", "הגלילי", "היו", "אוכלין", "בשר", "עוף", "בחלב"]

abbrev permittedIn (eliezersPlace : Bool) (act : Nat) : Bool := if eliezersPlace then decide (act = 0) else decide (act = 1)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 5).take 2 = ["של", "ר\"א"]) else
  if p = «rabbi-yose-hagelili» then decide ((words.drop 17).take 3 = ["ר'", "יוסי", "הגלילי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 4).take 8 = ["במקומו", "של", "ר\"א", "היו", "כורתין", "עצים", "לעשות", "פחמין"]) ∧
    (permittedIn true 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 15).take 10 = ["במקומו", "של", "ר'", "יוסי", "הגלילי", "היו", "אוכלין", "בשר", "עוף", "בחלב"]) ∧
    (permittedIn false 1 = true ∧ permittedIn false 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CharcoalAndPoultryInTheirPlaces
