import VerifiedTalmud.Catalog
/-! 56b:4–6. A bailee who received the animal enters the owner’s place. If the shepherd entered the owner’s place, that is already taught, so the mishna must mean the first bailee’s place. The first flag is handing to someone else; the second that this is the usual practice. The mishna speaks of the shepherd handing to his own assistant, which is the usual practice; handing to a stranger still leaves the first bailee liable. -/
namespace Talmud.ShepherdHandsToHisAssistant
open Catalog

def paragraph4 : List String := ["מסרה", "לרועה", "נכנס", "הרועה", "כו':", "אמרי", "תחתיו", "דמאן", "אילימא", "תחתיו", "דבעל", "בהמה", "תנינא", "חדא", "זמנא", "מסרו", "לשומר", "חנם", "ולשואל", "לנושא", "שכר", "ולשוכר", "כולן", "נכנסו", "תחת", "הבעלים", "אלא", "תחתיו", "דשומר"]
def paragraph5 : List String := ["ושומר", "קמא", "אפטר", "ליה", "לגמרי", "לימא", "תיהוי", "תיובתא", "דרבא", "דאמר", "רבא", "שומר", "שמסר", "לשומר", "חייב"]
def paragraph6 : List String := ["אמר", "לך", "רבא", "מאי", "מסרו", "לרועה", "לברזיליה", "דאורחיה", "דרועה", "למימסר", "לברזיליה"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev bailorLiable (handedToStranger customary : Bool) := handedToStranger && !customary

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 44).take 3 = ["אמר", "לך", "רבא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 22).take 4 = ["כולן", "נכנסו", "תחת", "הבעלים"]) ∧
    (bailorLiable false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 51).take 4 = ["דאורחיה", "דרועה", "למימסר", "לברזיליה"]) ∧
    (bailorLiable true true = false ∧ bailorLiable true c = !c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ShepherdHandsToHisAssistant
