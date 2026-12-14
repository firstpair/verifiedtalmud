import VerifiedTalmud.Catalog
/-! 20a:9. The first flag marks attending at once and the second finding an opening beyond regret. Attending at once without it is not proper. The first flag marks dissolving the vow too early and the second Rav Aḥa’s view. On his view such an authority is excommunicated. -/
namespace Talmud.CourtThatDissolvesTooSoon
open Catalog

def words : List String := ["אמר", "רב", "יוסף", "הואיל", "ואמרי", "רבנן", "אין", "נזקקים", "לו", "בי", "דינא", "דמזדקקי", "לא", "עביד", "שפיר", "רב", "אחא", "בר", "יעקב", "אומר", "משמתינן", "ליה:"]

abbrev actsProperly (attendsAtOnce foundCircumstance : Bool) := !attendsAtOnce || foundCircumstance
abbrev excommunicated (dissolvedEarly ahaView : Bool) := dissolvedEarly && ahaView

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 3 = ["אמר", "רב", "יוסף"]) else
  if p = «rav-aha-b-yaakov» then decide ((words.drop 15).take 4 = ["רב", "אחא", "בר", "יעקב"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 9).take 6 = ["בי", "דינא", "דמזדקקי", "לא", "עביד", "שפיר"]) ∧
    (actsProperly true false = false ∧ actsProperly false f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 15).take 7 = ["רב", "אחא", "בר", "יעקב", "אומר", "משמתינן", "ליה:"]) ∧
    (excommunicated d true = d ∧ excommunicated d false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.CourtThatDissolvesTooSoon
