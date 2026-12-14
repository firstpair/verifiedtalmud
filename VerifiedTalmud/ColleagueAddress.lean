import VerifiedTalmud.Catalog
/-! 27b:3–4. The flag records the standing of a disciple who is also a colleague. Use instants for the prayer, the bath and nightfall as the report orders them. -/
namespace Talmud.ColleagueAddress
open Catalog

def paragraph3 : List String := ["שאני", "רבי", "ירמיה", "בר", "אבא", "דתלמיד", "חבר", "הוה", "והיינו", "דקאמר", "ליה", "רבי", "ירמיה", "בר", "אבא", "לרב", "מי", "בדלת", "אמר", "ליה", "אין", "בדילנא", "ולא", "אמר", "מי", "בדיל", "מר"]
def paragraph4 : List String := ["ומי", "בדיל", "והאמר", "רבי", "אבין", "פעם", "אחת", "התפלל", "רבי", "של", "שבת", "בערב", "שבת", "ונכנס", "למרחץ", "ויצא", "ושנה", "לן", "פרקין", "ועדיין", "לא", "חשכה", "אמר", "רבא", "ההוא", "דנכנס", "להזיע", "וקודם", "גזירה", "הוה"]

def words : List String := paragraph3 ++ paragraph4
abbrev formal (colleague : Bool) := !colleague

def inPassage (p : Person) : Bool :=
  if p = «rav-yirmeyah-b-abba» then decide ((words.drop 2).take 3 = ["ירמיה", "בר", "אבא"]) else
  if p = «rav» then decide ((words.drop 15).take 1 = ["לרב"]) else
  if p = «rabi» then decide ((words.drop 34).take 2 = ["התפלל", "רבי"]) else
  if p = «rava» then decide ((words.drop 50).take 1 = ["רבא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 5).take 3 = ["דתלמיד", "חבר", "הוה"] ∧
     (words.drop 22).take 5 = ["ולא", "אמר", "מי", "בדיל", "מר"]) ∧
    (formal c = false ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (p b d : Nat) :
    (inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 34).take 8 = ["התפלל", "רבי", "של", "שבת", "בערב", "שבת", "ונכנס", "למרחץ"] ∧
     (words.drop 46).take 3 = ["ועדיין", "לא", "חשכה"]) ∧
    (p < b → b < d → p < d) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ColleagueAddress
