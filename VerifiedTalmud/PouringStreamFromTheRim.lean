import VerifiedTalmud.Catalog
/-! 72b:6–7. First flag: a gentile pours, so the stream comes by his force; second: the wine has left the barrel. The same flags. The gentile’s force forbids only by rabbinic law; the Sages decreed on what came out, not on what is inside. -/
namespace Talmud.PouringStreamFromTheRim
open Catalog

def paragraph6 : List String := ["ת\"ש", "המערה", "מחבית", "לבור", "קילוח", "היורד", "משפת", "חבית", "למטה", "אסור", "תרגמה", "רב", "ששת", "בעובד", "כוכבים", "המערה", "דאתי", "מכחו"]
def paragraph7 : List String := ["אי", "עובד", "כוכבים", "המערה", "אפי'", "גוא", "דחביתא", "נמי", "מתסר", "כח", "דעובד", "כוכבים", "מדרבנן", "הוא", "דאסיר", "ההוא", "דנפק", "לבראי", "גזרו", "ביה", "רבנן", "ההוא", "דלגואי", "לא", "גזרו", "ביה", "רבנן"]

def words : List String := paragraph6 ++ paragraph7
abbrev forbidden (gentilePours outsideBarrel : Bool) : Bool := gentilePours && outsideBarrel

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 12).take 1 = ["ששת"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 4).take 6 = ["קילוח", "היורד", "משפת", "חבית", "למטה", "אסור"]) ∧
    (forbidden true true = true ∧ forbidden false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (g : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 39).take 6 = ["ההוא", "דלגואי", "לא", "גזרו", "ביה", "רבנן"]) ∧
    (forbidden true false = false ∧ forbidden g false = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.PouringStreamFromTheRim
