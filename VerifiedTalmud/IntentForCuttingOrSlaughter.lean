import VerifiedTalmud.Catalog
/-! 31b:18–19. The flags mark a requirement of intent for cutting and for the slaughter. The Rabbis require the first without the second. The verse says “you shall slaughter”, not “you shall cut”, so the two requirements stand or fall together. -/
namespace Talmud.IntentForCuttingOrSlaughter
open Catalog

def paragraph18 : List String := ["ורבנן", "נהי", "דלא", "בעינן", "כוונה", "לזביחה", "לחתיכה", "בעינן"]
def paragraph19 : List String := ["אמר", "רבא", "בהא", "זכנהו", "רבי", "נתן", "לרבנן", "מי", "כתיב", "וחתכת", "(דברים", "יב,", "כא)", "וזבחת", "כתיב", "אי", "בעינן", "כוונה", "לחתיכה", "אפילו", "לזביחה", "נמי", "ליבעי", "אי", "לא", "בעינן", "כוונה", "לזביחה", "לחתיכה", "נמי", "לא", "ליבעי"]

def words : List String := paragraph18 ++ paragraph19
abbrev consistent (forCutting forSlaughter : Bool) := forCutting == forSlaughter

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 8).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 13).take 1 = ["נתן"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 1).take 7 = ["נהי", "דלא", "בעינן", "כוונה", "לזביחה", "לחתיכה", "בעינן"]) ∧
    (consistent true false = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (c z : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 31).take 9 = ["אי", "לא", "בעינן", "כוונה", "לזביחה", "לחתיכה", "נמי", "לא", "ליבעי"]) ∧
    (consistent c z = true ↔ c = z) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases z <;> decide

end Talmud.IntentForCuttingOrSlaughter
