import VerifiedTalmud.Catalog
/-! 13b:11–12. The flags mark wine and oil. Let r be the year of taking root and p the year the produce ripened. -/
namespace Talmud.BlendingAndRipening
open Catalog

def paragraph11 : List String := ["א\"ר", "יצחק", "בר", "נחמני", "אמר", "שמואל", "הלכה", "כרבי", "יוסי", "בן", "כיפר", "שאמר", "משום", "ר\"ש", "שזורי", "מתקיף", "לה", "רבי", "זירא", "ומי", "אמר", "שמואל", "הכי", "והאמר", "שמואל", "לכל", "אין", "בילה", "חוץ", "מיין", "ושמן"]
def paragraph12 : List String := ["אשתמיטתיה", "הא", "דאמר", "שמואל", "הכל", "הולך", "אחר", "גמר", "פרי"]

def words : List String := paragraph11 ++ paragraph12
abbrev blends (wine oil : Bool) := wine || oil
def tithedAs (rooted ripe : Nat) := ripe

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 3 = ["אמר", "שמואל", "הלכה"]) else
  if p = «rabbi-yose-b-kippar» then decide ((words.drop 8).take 3 = ["יוסי", "בן", "כיפר"]) else
  if p = «rav-zera» then decide ((words.drop 15).take 4 = ["מתקיף", "לה", "רבי", "זירא"]) else
  false

theorem textualCase (w o : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yose-b-kippar» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 25).take 6 = ["לכל", "אין", "בילה", "חוץ", "מיין", "ושמן"]) ∧
    (blends w o = false ↔ w = false ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases o <;> decide

theorem consequence (r p : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yose-b-kippar» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 35).take 5 = ["הכל", "הולך", "אחר", "גמר", "פרי"]) ∧
    (tithedAs r p = p ∧ (tithedAs r p = r ↔ p = r)) := by
  refine ⟨by decide, ?_⟩
  unfold tithedAs
  omega

end Talmud.BlendingAndRipening
