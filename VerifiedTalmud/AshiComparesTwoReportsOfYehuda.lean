import VerifiedTalmud.Catalog
/-! 2a:24. Rav Ashi is the questioner. The edition identifies the two reports as a baraita and a mishna about Rabbi Yehuda. Both attributions end in Yehuda, with different connecting prefixes. The line raises a difficulty without resolving it. -/
namespace Talmud.AshiComparesTwoReportsOfYehuda
open Catalog

def words : List String := ["רב", "אשי", "קשיא", "ליה", "דר'", "יהודה", "אדר'", "יהודה"]

abbrev objection : Person × Person := («rav-ashi»,«rabbi-yehudah-b-ilai»)

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 2 = ["רב", "אשי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 4).take 2 = ["דר'", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 4 = ["רב", "אשי", "קשיא", "ליה"]) ∧
    (objection.1 = «rav-ashi» ∧ objection.2 = «rabbi-yehudah-b-ilai» ∧ objection.1 ≠ objection.2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 4 = ["דר'", "יהודה", "אדר'", "יהודה"]) ∧
    (words[5]? = some "יהודה" ∧ words[7]? = words[5]? ∧ words[4]? ≠ words[6]?) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AshiComparesTwoReportsOfYehuda
