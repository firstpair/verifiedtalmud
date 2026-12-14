import VerifiedTalmud.Catalog
/-! 35b:20–21. Rav attributes the decree to Daniel. Shmuel’s view follows in the text. The flag records eating bread of non-Jews. -/
namespace Talmud.DecreeOnOil
open Catalog

def paragraph20 : List String := ["איבו", "הוה", "מנכית", "ואכיל", "פת", "אבי", "מצרי", "אמר", "להו", "רבא", "ואיתימא", "רב", "נחמן", "בר", "יצחק", "לא", "תשתעו", "בהדיה", "דאיבו", "דקאכיל", "לחמא", "דארמאי:"]
def paragraph21 : List String := ["והשמן", "שלהן:", "שמן", "רב", "אמר", "דניאל", "גזר", "עליו", "ושמואל", "אמר"]

def words : List String := paragraph20 ++ paragraph21
abbrev decreed (p : Person) : Bool := p = «daniel»
abbrev shunned (eatsTheirBread : Bool) := eatsTheirBread

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 25).take 2 = ["רב", "אמר"]) else
  if p = «daniel» then decide ((words.drop 27).take 1 = ["דניאל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 30).take 1 = ["ושמואל"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «daniel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 24).take 6 = ["שמן", "רב", "אמר", "דניאל", "גזר", "עליו"]) ∧
    (decreed «daniel» = true ∧ ∀ p : Person, decreed p = true → p = «daniel») := by
  refine ⟨by decide, ?_⟩
  refine ⟨by simp [decreed], ?_⟩; intro p h; simpa [decreed] using h

theorem consequence (e : Bool) :
    (inPassage «rav» = true ∧
     inPassage «daniel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 15).take 7 = ["לא", "תשתעו", "בהדיה", "דאיבו", "דקאכיל", "לחמא", "דארמאי:"]) ∧
    (shunned e = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.DecreeOnOil
