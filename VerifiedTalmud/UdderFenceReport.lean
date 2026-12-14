import VerifiedTalmud.Catalog
/-! 110a:2. The first flag marks a general prohibition, the second a local safeguard. The reported teacher denies having taught any law about udder. The reply explains Rav’s ruling as a fence for an unguarded place. Both grounds must be absent for permission in this model. -/
namespace Talmud.UdderFenceReport
open Catalog

def words : List String := ["כי", "סליק", "רבי", "אלעזר", "אשכחיה", "לזעירי", "אמר", "ליה", "איכא", "תנא", "דאתנייה", "לרב", "כחל", "אחוייה", "לרב", "יצחק", "בר", "אבודימי", "אמר", "ליה", "אני", "לא", "שניתי", "לו", "כחל", "כל", "עיקר", "ורב", "בקעה", "מצא", "וגדר", "בה", "גדר"]

abbrev forbiddenThere (law fence : Bool) := law || fence

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 3).take 1 = ["אלעזר"]) else
  if p = «zeiri» then decide ((words.drop 5).take 1 = ["לזעירי"]) else
  if p = «rav» then decide ((words.drop 11).take 1 = ["לרב"]) else
  if p = «rav-yitzhak-b-avudimi» then decide ((words.drop 15).take 3 = ["יצחק", "בר", "אבודימי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «zeiri» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-yitzhak-b-avudimi» = true ∧
     (words.drop 20).take 7 = ["אני", "לא", "שניתי", "לו", "כחל", "כל", "עיקר"]) ∧
    (forbiddenThere false f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (l f : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «zeiri» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-yitzhak-b-avudimi» = true ∧
     (words.drop 27).take 6 = ["ורב", "בקעה", "מצא", "וגדר", "בה", "גדר"]) ∧
    (forbiddenThere l f = false ↔ l = false ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases f <;> decide

end Talmud.UdderFenceReport
