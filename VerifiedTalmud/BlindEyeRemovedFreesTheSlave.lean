import VerifiedTalmud.Catalog
/-! 24b:18–19. Yes, says Rav Sheshet: he now lacks a limb, which is more than a blemish. The flags mark the eye already blind and its removal. Being unblemished and male are required of animal offerings and not of birds, yet a bird missing a limb is unfit; lacking a limb is graver than a blemish. The flags mark an animal and a bird. -/
namespace Talmud.BlindEyeRemovedFreesTheSlave
open Catalog

def paragraph18 : List String := ["א\"ר", "ששת", "הרי", "שהיתה", "עינו", "סמויה", "וחטטה", "עבד", "יוצא", "בהן", "לחירות", "מ\"ט", "מחוסר", "אבר", "הוא"]
def paragraph19 : List String := ["ותנא", "תונא", "תמות", "וזכרות", "בבהמה", "ואין", "תמות", "וזכרות", "בעופות"]

def words : List String := paragraph18 ++ paragraph19
abbrev freed (eyeAlreadyBlind removedEntirely : Bool) : Bool := removedEntirely || (eyeAlreadyBlind && removedEntirely)
abbrev blemishRule (isAnimal isBird : Bool) : Bool := isAnimal && !isBird

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 0).take 2 = ["א\"ר", "ששת"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 2).take 5 = ["הרי", "שהיתה", "עינו", "סמויה", "וחטטה"]) ∧
    (freed b true = true ∧ freed b false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 20).take 4 = ["ואין", "תמות", "וזכרות", "בעופות"]) ∧
    (blemishRule true false = true ∧ blemishRule a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.BlindEyeRemovedFreesTheSlave
