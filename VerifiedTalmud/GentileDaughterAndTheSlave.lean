import VerifiedTalmud.Catalog
/-! 58b:10–11. The flags mark that we follow this version of Rav Huna and that the woman is his daughter. Then she is forbidden to him; the Gemara rejects his proof from Adam. The flags mark that he has left the status of a gentile and has not entered that of a Jew. With both, neither set of prohibitions applies. -/
namespace Talmud.GentileDaughterAndTheSlave
open Catalog

def paragraph10 : List String := ["ואיכא", "דאמרי", "אמר", "רב", "הונא", "כותי", "אסור", "בבתו", "תדע", "שלא", "נשא", "אדם", "את", "בתו", "ולא", "היא", "התם", "היינו", "טעמא", "כדי", "שישא", "קין", "את", "אחותו", "משום", "דעולם", "חסד", "יבנה"]
def paragraph11 : List String := ["אמר", "רב", "חסדא", "עבד", "מותר", "באמו", "ומותר", "בבתו", "יצא", "מכלל", "כותי", "ולכלל", "ישראל", "לא", "בא"]

def words : List String := paragraph10 ++ paragraph11
abbrev daughterForbidden (hunaView isDaughter : Bool) : Bool := hunaView && isDaughter
abbrev slavePermitted (leftGentile notYetJew : Bool) : Bool := leftGentile && notYetJew

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 3).take 2 = ["רב", "הונא"]) else
  if p = «rav-chisda» then decide ((words.drop 29).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (h d : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 5).take 3 = ["כותי", "אסור", "בבתו"]) ∧
    (daughterForbidden h d = true ↔ h = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases d <;> decide

theorem consequence (g j : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 36).take 7 = ["יצא", "מכלל", "כותי", "ולכלל", "ישראל", "לא", "בא"]) ∧
    (slavePermitted g j = true ↔ g = true ∧ j = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases j <;> decide

end Talmud.GentileDaughterAndTheSlave
