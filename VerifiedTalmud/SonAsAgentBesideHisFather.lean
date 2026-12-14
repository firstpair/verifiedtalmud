import VerifiedTalmud.Catalog
/-! 66a:15–16. The husband told two of the three present to write. The first flag marks a son appointed beside his father; the second the father’s death. If the son was not appointed, only the father and the third man were agents. The record stores the three positions; Rava states the halakha. Rav Naḥman without a patronymic is taken as bar Yaakov. -/
namespace Talmud.SonAsAgentBesideHisFather
open Catalog

def paragraph15 : List String := ["ההוא", "גברא", "דעל", "לבי", "כנישתא", "אשכח", "מקרי", "ינוקא", "ובריה", "דיתבי", "ויתיב", "איניש", "אחרינא", "גבייהו", "אמר", "להו", "בי", "תרי", "מינייכו", "נכתבו", "גיטא", "לדביתהו", "לסוף", "שכיב", "מקרי", "ינוקא", "מי", "משוו", "אינשי", "ברא", "שליחא", "במקום", "אבא", "או", "לא"]
def paragraph16 : List String := ["רב", "נחמן", "אמר", "לא", "משוו", "אינשי", "ברא", "שליחא", "במקום", "אבא", "ורב", "פפי", "אמר", "משוו", "אינשי", "ברא", "שליחא", "במקום", "אבא", "אמר", "רבא", "הילכתא", "משוו", "אינשי", "ברא", "שליח'", "במקום", "אבא"]

def words : List String := paragraph15 ++ paragraph16
abbrev survivorsMayWrite (sonAppointed fatherDied : Bool) := !fatherDied || sonAppointed
abbrev appointsSon (p : Person) : Option Bool := if p = «rav-nachman-b-yaakov» then some false else if p = «rav-pappi» then some true else if p = «rava» then some true else none

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 35).take 5 = ["רב", "נחמן", "אמר", "לא", "משוו"]) else
  if p = «rav-pappi» then decide ((words.drop 45).take 4 = ["ורב", "פפי", "אמר", "משוו"]) else
  if p = «rava» then decide ((words.drop 54).take 3 = ["אמר", "רבא", "הילכתא"]) else
  false

theorem textualCase (a d : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-pappi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 16).take 6 = ["בי", "תרי", "מינייכו", "נכתבו", "גיטא", "לדביתהו"] ∧
     (words.drop 22).take 4 = ["לסוף", "שכיב", "מקרי", "ינוקא"]) ∧
    (survivorsMayWrite true d = true ∧ survivorsMayWrite false true = false ∧ survivorsMayWrite a false = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases d <;> decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-pappi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 56).take 4 = ["הילכתא", "משוו", "אינשי", "ברא"]) ∧
    (appointsSon «rav-nachman-b-yaakov» = some false ∧ appointsSon «rav-pappi» = some true ∧ appointsSon «rava» = some true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SonAsAgentBesideHisFather
