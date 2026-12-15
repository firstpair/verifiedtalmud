import VerifiedTalmud.Catalog
/-! 43a:5. Rabbi Yitzḥak son of Rabbi Yosef reports it from Rabbi Yoḥanan. The triple records reporter, authority and adopted opinion in order. Rabbi Yoḥanan follows Rabbi Yosei son of Rabbi Yehuda. The aligned edition supplies the case of a perforated gallbladder. In that case perforation suffices even without another disqualifying condition. -/
namespace Talmud.YohananRulesOnThePerforatedGallbladder
open Catalog

def words : List String := ["אמר", "רבי", "יצחק", "בר'", "יוסף", "אמר", "רבי", "יוחנן", "הלכה", "כר'", "יוסי", "בר'", "יהודה"]

abbrev report : Person × Person × Person := («rav-yitzhak-b-yosef», «rabbi-yochanan-b-napacha», «rabbi-yose-b-yehudah»)
abbrev disqualified (perforated otherGround : Bool) := perforated || otherGround

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-yosef» then decide ((words.drop 1).take 4 = ["רבי", "יצחק", "בר'", "יוסף"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 10).take 3 = ["יוסי", "בר'", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 0).take 8 = ["אמר", "רבי", "יצחק", "בר'", "יוסף", "אמר", "רבי", "יוחנן"]) ∧
    (report.1 = «rav-yitzhak-b-yosef» ∧ report.2.1 = «rabbi-yochanan-b-napacha») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g : Bool) :
    (inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 8).take 5 = ["הלכה", "כר'", "יוסי", "בר'", "יהודה"]) ∧
    (report.2.2 = «rabbi-yose-b-yehudah» ∧ disqualified true g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.YohananRulesOnThePerforatedGallbladder
