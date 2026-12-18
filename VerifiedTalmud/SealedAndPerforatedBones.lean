import VerifiedTalmud.Catalog
/-! 125a:1–2. The first group includes the sacrificial case. The second covers carcass and creeping animal bones under the conditions described. Compare contact alone. Compare sealed and minimally perforated bones in a fixed group. Leave the separate discussion of carrying aside. -/
namespace Talmud.SealedAndPerforatedBones
open Catalog

def paragraph1 : List String := ["וקולית", "המוקדשין", "הנוגע", "בהן", "בין", "סתומים", "בין", "נקובים", "טמא"]
def paragraph2 : List String := ["קולית", "נבלה", "וקולית", "השרץ", "הנוגע", "בהם", "סתומים", "טהורים", "נקובים", "כל", "שהוא", "מטמא", "במגע", "מנין", "שאף", "במשא", "ת\"ל", "(ויקרא", "יא,", "כז)", "הנוגע", "והנושא", "את", "שבא", "לכלל", "מגע", "בא", "לכלל", "משא", "לא", "בא", "לכלל", "מגע", "לא", "בא", "לכלל", "משא:"]

def words : List String := paragraph1 ++ paragraph2
abbrev contact1888 (firstClass perforated : Bool) := firstClass || perforated

theorem textualCase (p : Bool) :
    ((words.drop 4).take 5 = ["בין", "סתומים", "בין", "נקובים", "טמא"] ∧
     (words.drop 15).take 7 = ["סתומים", "טהורים", "נקובים", "כל", "שהוא", "מטמא", "במגע"]) ∧
    (contact1888 true p ≠ contact1888 false p ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (g : Bool) :
    ((words.drop 13).take 4 = ["הנוגע", "בהם", "סתומים", "טהורים"] ∧
     (words.drop 17).take 5 = ["נקובים", "כל", "שהוא", "מטמא", "במגע"]) ∧
    (contact1888 g false ≠ contact1888 g true ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.SealedAndPerforatedBones
