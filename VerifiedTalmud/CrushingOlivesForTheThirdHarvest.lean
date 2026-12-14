import VerifiedTalmud.Catalog
/-! 86a:25–27. The first flag says the olives are crushed in a mortar rather than ground in a mill; the second that they are put around the basket rather than into it. Rabbi Yehuda requires both. It matches neither view in full: the anonymous tanna agrees with Rabbi Yehuda on one point and disagrees on the other. -/
namespace Talmud.CrushingOlivesForTheThirdHarvest
open Catalog

def paragraph25 : List String := ["רבי", "יהודה", "אומר", "לא", "היה", "טוחנו", "בריחים", "אלא", "כותשו", "במכתשת", "ולא", "היה", "טוען", "בקורה", "אלא", "באבנים", "ולא", "היה", "נותנו", "בסלין", "אלא", "לתוך", "סביבות", "הסל"]
def paragraph26 : List String := ["הא", "גופא", "קשיא", "כותש", "מני", "רבי", "יהודה", "היא", "תוך", "הסל", "אתאן", "לרבנן"]
def paragraph27 : List String := ["האי", "תנא", "סבר", "לה", "כותיה", "בחדא", "ופליג", "עליה", "בחדא:"]

def words : List String := paragraph25 ++ paragraph26 ++ paragraph27
abbrev yehudaMethod (crushInMortar aroundTheBasket : Bool) := crushInMortar && aroundTheBasket
abbrev rabbisMethod (crushInMortar aroundTheBasket : Bool) := !crushInMortar && !aroundTheBasket

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 5 = ["רבי", "יהודה", "אומר", "לא", "היה"]) else
  false

theorem textualCase (c b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 7 = ["לא", "היה", "טוחנו", "בריחים", "אלא", "כותשו", "במכתשת"]) ∧
    (yehudaMethod c b = true ↔ c = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 27).take 9 = ["כותש", "מני", "רבי", "יהודה", "היא", "תוך", "הסל", "אתאן", "לרבנן"]) ∧
    (yehudaMethod true b = b ∧ rabbisMethod true b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.CrushingOlivesForTheThirdHarvest
