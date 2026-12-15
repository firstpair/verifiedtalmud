import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 28a:16. Keep the patient distinct from the earlier Yaakov called the heretic. The text supplies no patronymic. The only remaining token is the verb. The account continues on 28b. -/
namespace Talmud.ThePatientAtTheTurnOfThePage
open Catalog

def words : List String := ["רבי", "יעקב", "חש"]

abbrev patient := words.take 2
abbrev complaint := words.drop 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-avodah-zarah-28a» then decide ((words.drop 0).take 2 = ["רבי", "יעקב"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yaakov-avodah-zarah-28a» = true ∧
     (words.drop 0).take 3 = ["רבי", "יעקב", "חש"]) ∧
    (patient = ["רבי","יעקב"] ∧ complaint = ["חש"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yaakov-avodah-zarah-28a» = true ∧
     (words.drop 1).take 2 = ["יעקב", "חש"]) ∧
    (complaint.length = 1 ∧ complaint.drop 1 = []) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThePatientAtTheTurnOfThePage
