import VerifiedTalmud.Catalog
/-! 38b:7. Items 0–4 are caper buds, leeks, matalya, hot water and roasted grain; item 5 is a roasted egg. The first five are permitted, the egg forbidden. The first flag marks the vote of Rabbi Yehuda HaNasi and his court, the second oil of gentiles. They voted and permitted it. -/
namespace Talmud.CapersEggsAndTheOilOfGentiles
open Catalog

def words : List String := ["ת\"ר", "הקפריסין", "והקפלוטות", "והמטליא", "והחמין", "והקליות", "שלהן", "מותרין", "ביצה", "צלויה", "אסורה", "שמן", "רבי", "יהודה", "הנשיא", "ובית", "דינו", "נמנו", "עליו", "והתירוהו"]

abbrev permittedFood (item : Nat) : Bool := item != 5
abbrev oilPermitted (courtVoted gentileOil : Bool) : Bool := courtVoted || !gentileOil

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 12).take 3 = ["רבי", "יהודה", "הנשיא"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 1).take 7 = ["הקפריסין", "והקפלוטות", "והמטליא", "והחמין", "והקליות", "שלהן", "מותרין"] ∧
     (words.drop 8).take 3 = ["ביצה", "צלויה", "אסורה"]) ∧
    (permittedFood 0 = true ∧ permittedFood 4 = true ∧ permittedFood 5 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 11).take 9 = ["שמן", "רבי", "יהודה", "הנשיא", "ובית", "דינו", "נמנו", "עליו", "והתירוהו"]) ∧
    (oilPermitted true g = true ∧ oilPermitted false true = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.CapersEggsAndTheOilOfGentiles
