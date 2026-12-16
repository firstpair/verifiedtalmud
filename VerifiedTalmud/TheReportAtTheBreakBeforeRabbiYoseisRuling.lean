import VerifiedTalmud.Catalog
/-! 12b:14. The page ends with the transmission formula. Its first name is Rabba bar bar Ḥana, the reporter. Its last is Rabbi Yoḥanan, the authority cited. The first ruling on 13a continues this introduction. Rav Yehuda’s report from Rav starts afresh there. Neither later participant occurs in the present two-link formula. -/
namespace Talmud.TheReportAtTheBreakBeforeRabbiYoseisRuling
open Catalog

def words : List String := ["אמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן"]

def chain960 := [«rabbah-bar-bar-chanah», «rabbi-yochanan-b-napacha»]

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 1).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 7 = ["אמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן"]) ∧
    (chain960.head? = some «rabbah-bar-bar-chanah» ∧ chain960.getLast? = some «rabbi-yochanan-b-napacha» ∧ «rabbah-bar-bar-chanah» ≠ «rabbi-yochanan-b-napacha») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 2 = ["א\"ר", "יוחנן"]) ∧
    (chain960.reverse ≠ chain960 ∧ chain960.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheReportAtTheBreakBeforeRabbiYoseisRuling
