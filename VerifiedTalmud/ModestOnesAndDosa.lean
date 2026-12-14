import VerifiedTalmud.Catalog
/-! 69b:11–12. Abaye says he would have reasoned this way had Rabbi Yoḥanan not equated the two views. A remedy for the thief covers the poor all the more. On this reading Rabbi Dosa’s remedy is for the poor alone. -/
namespace Talmud.ModestOnesAndDosa
open Catalog

def paragraph11 : List String := ["אמר", "אביי", "אי", "לאו", "דא\"ר", "יוחנן", "צנועין", "ורבי", "דוסא", "אמרו", "דבר", "אחד", "הוה", "אמינא", "צנועין", "אית", "להו", "דרבי", "דוסא", "ורבי", "דוסא", "לית", "ליה", "דצנועין"]
def paragraph12 : List String := ["צנועין", "אית", "להו", "דרבי", "דוסא", "ומה", "בגנב", "עבדו", "רבנן", "תקנתא", "עניים", "צריכא", "למימר", "ר'", "דוסא", "לית", "ליה", "דצנועין", "עניים", "הוא", "דעבדו", "להו", "רבנן", "תקנתא", "אבל", "גנב", "לא", "עבדו", "ליה", "רבנן", "תקנתא"]

def words : List String := paragraph11 ++ paragraph12
abbrev remedy (thief poor : Bool) := thief || poor
abbrev dosaOnly (_thief poor : Bool) := poor

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 1 = ["יוחנן"]) else
  if p = «rabbi-dosa» then decide ((words.drop 7).take 2 = ["ורבי", "דוסא"]) else
  false

theorem textualCase (t p : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-dosa» = true ∧
     (words.drop 29).take 8 = ["ומה", "בגנב", "עבדו", "רבנן", "תקנתא", "עניים", "צריכא", "למימר"]) ∧
    (remedy true p = true ∧ remedy t true = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases p <;> decide

theorem consequence (t p : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-dosa» = true ∧
     (words.drop 42).take 13 = ["עניים", "הוא", "דעבדו", "להו", "רבנן", "תקנתא", "אבל", "גנב", "לא", "עבדו", "ליה", "רבנן", "תקנתא"]) ∧
    (remedy t p ≠ dosaOnly t p ↔ t = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases p <;> decide

end Talmud.ModestOnesAndDosa
