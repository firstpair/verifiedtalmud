import VerifiedTalmud.Catalog
/-! 80a:5–6. The first flag says the animal is a surplus replacement, the second that in the parallel case a sin offering would be left to die. Then it needs no loaves; where a sin offering would graze, it does. The first flag says the lost first animal was found, the second that a replacement had been designated. With both standing he may bring either with its loaves, and the second needs none. -/
namespace Talmud.LostThanksOfferingAndItsLoaves
open Catalog

def paragraph5 : List String := ["אמר", "שמואל", "כל", "שבחטאת", "מתה", "בתודה", "אין", "טעונה", "לחם", "כל", "שבחטאת", "רועה", "בתודה", "טעונה", "לחם"]
def paragraph6 : List String := ["מתיב", "רב", "עמרם", "מהו", "אומר", "(ויקרא", "ז,", "יב)", "התודה", "יקריב", "מנין", "למפריש", "תודתו", "ואבדה", "והפריש", "אחרת", "תחתיה", "ונמצאת", "הראשונה", "והרי", "שתיהן", "עומדות", "מנין", "שאיזו", "מהן", "שירצה", "יקריב", "ולחמה", "עמה", "תלמוד", "לאמר", "התודה", "יקריב", "יכול", "תהא", "שניה", "טעונה", "לחם", "תלמוד", "לאמר", "יקריבנו", "אחד", "ולא", "שנים"]

def words : List String := paragraph5 ++ paragraph6
abbrev loavesRequired (surplusReplacement sinOfferingWouldDie : Bool) := !(surplusReplacement && sinOfferingWouldDie)
abbrev chooseEither (firstFound secondDesignated : Bool) := firstFound && secondDesignated

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 4 = ["אמר", "שמואל", "כל", "שבחטאת"]) else
  if p = «rav-amram» then decide ((words.drop 15).take 3 = ["מתיב", "רב", "עמרם"]) else
  false

theorem textualCase (s d : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-amram» = true ∧
     (words.drop 2).take 7 = ["כל", "שבחטאת", "מתה", "בתודה", "אין", "טעונה", "לחם"]) ∧
    (loavesRequired s d = false ↔ s = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

theorem consequence (f s : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-amram» = true ∧
     (words.drop 34).take 10 = ["והרי", "שתיהן", "עומדות", "מנין", "שאיזו", "מהן", "שירצה", "יקריב", "ולחמה", "עמה"]) ∧
    (chooseEither f s = true ↔ f = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> decide

end Talmud.LostThanksOfferingAndItsLoaves
