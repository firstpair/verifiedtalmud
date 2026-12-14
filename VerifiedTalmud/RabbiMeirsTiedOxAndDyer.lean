import VerifiedTalmud.Catalog
/-! 99b:11–13. The first flag selects Rabbi Meir’s view, the second says the owner secured the ox properly. On Rabbi Meir’s view the owner is liable even so; on the other view proper securing exempts him. The dyer who was told to dye red and dyed black pays the owner the value of his wool on Rabbi Meir’s view. The tied ox is set aside because there the Sages argue from verses. -/
namespace Talmud.RabbiMeirsTiedOxAndDyer
open Catalog

def paragraph11 : List String := ["דתנן", "קשרו", "בעליו", "במוסירה", "ונעל", "בפניו", "כראוי", "ויצא", "והזיק", "בין", "תם", "בין", "מועד", "חייב", "דברי", "רבי", "מאיר"]
def paragraph12 : List String := ["התם", "בקראי", "פליגי"]
def paragraph13 : List String := ["אלא", "הא", "רבי", "מאיר", "דתנן", "לצבוע", "לו", "אדום", "וצבעו", "שחור", "שחור", "וצבעו", "אדום", "רבי", "מאיר", "אומר", "נותן", "לו", "דמי", "צמרו", "התם", "בידים", "קלאו", "מיניה"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev ownerLiable (meir properlySecured : Bool) : Bool := meir || !properlySecured
abbrev dyerPaysWool (meir wrongColour : Bool) : Bool := meir && wrongColour

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 14).take 3 = ["דברי", "רבי", "מאיר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 9).take 8 = ["בין", "תם", "בין", "מועד", "חייב", "דברי", "רבי", "מאיר"]) ∧
    (ownerLiable true s = true ∧ ownerLiable false true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 33).take 7 = ["רבי", "מאיר", "אומר", "נותן", "לו", "דמי", "צמרו"]) ∧
    (dyerPaysWool true true = true ∧ dyerPaysWool false true = false ∧ dyerPaysWool true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbiMeirsTiedOxAndDyer
