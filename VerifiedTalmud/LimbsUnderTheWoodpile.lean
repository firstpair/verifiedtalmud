import VerifiedTalmud.Catalog
/-! 26b:19–20. The flags mark limbs placed beneath the woodpile or beside it. The question is left unresolved, so this is only the literal test. His case differs from Ḥizkiya’s in position only. -/
namespace Talmud.LimbsUnderTheWoodpile
open Catalog

def paragraph19 : List String := ["בעי", "חזקיה", "אברין", "שסידרן", "וסידר", "עליהן", "את", "המערכה", "מהו", "על", "העצים", "אמר", "רחמנא", "דוקא", "על", "העצים", "או", "דלמא", "כיון", "דכתיב", "קרא", "אחרינא", "אשר", "תאכל", "האש", "את", "העולה", "על", "המזבח", "אי", "בעי", "הכי", "עביד", "אי", "בעי", "הכי", "עביד", "תיקו:"]
def paragraph20 : List String := ["בעי", "רבי", "יצחק", "נפחא", "אברין", "שסידרן", "בצידי", "המערכה", "מהו", "אליבא", "דמ\"ד", "על", "ממש", "לא", "תיבעי", "לך"]

def words : List String := paragraph19 ++ paragraph20
abbrev onWood (below beside : Bool) := !below && !beside

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 1).take 1 = ["חזקיה"]) else
  if p = «rabbi-yitzhak-nappaha» then decide ((words.drop 40).take 2 = ["יצחק", "נפחא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbi-yitzhak-nappaha» = true ∧
     (words.drop 2).take 7 = ["אברין", "שסידרן", "וסידר", "עליהן", "את", "המערכה", "מהו"]) ∧
    (onWood b false = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (s : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbi-yitzhak-nappaha» = true ∧
     (words.drop 42).take 5 = ["אברין", "שסידרן", "בצידי", "המערכה", "מהו"]) ∧
    (onWood false s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.LimbsUnderTheWoodpile
