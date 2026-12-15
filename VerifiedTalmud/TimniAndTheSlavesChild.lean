import VerifiedTalmud.Catalog
/-! 44b:16–17. All agree that the child of a slave or gentile with a Jewish woman is a mamzer. The flags mark Shimon HaTimni’s view, a slave or gentile father, and a union forbidden only by a prohibition. Shimon HaTimni, who holds that no mamzer results from unions forbidden by a mere prohibition, still agrees here; the second conjunct gives the contrary view that such a union does yield a mamzer. -/
namespace Talmud.TimniAndTheSlavesChild
open Catalog

def paragraph16 : List String := ["אמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "הכל", "מודים", "בעבד", "ועובד", "כוכבים", "הבא", "על", "בת", "ישראל", "שהולד", "ממזר"]
def paragraph17 : List String := ["מאן", "הכל", "מודים", "שמעון", "התימני", "דאע\"ג", "דאמר", "שמעון", "התימני", "אין", "ממזר", "מחייבי", "לאוין", "ה\"מ"]

def words : List String := paragraph16 ++ paragraph17
abbrev mamzerFor (timniView slaveOrGentile negativeOnly : Bool) : Bool := slaveOrGentile || (negativeOnly && !timniView)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 1).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 2 = ["יוחנן", "הכל"]) else
  if p = «shimon-hatimni» then decide ((words.drop 21).take 2 = ["שמעון", "התימני"]) else
  false

theorem textualCase (t n : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-hatimni» = true ∧
     (words.drop 7).take 11 = ["הכל", "מודים", "בעבד", "ועובד", "כוכבים", "הבא", "על", "בת", "ישראל", "שהולד", "ממזר"]) ∧
    (mamzerFor t true n = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases n <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-hatimni» = true ∧
     (words.drop 27).take 4 = ["אין", "ממזר", "מחייבי", "לאוין"]) ∧
    (mamzerFor true false true = false ∧ mamzerFor false false true = true ∧ mamzerFor t true true = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TimniAndTheSlavesChild
