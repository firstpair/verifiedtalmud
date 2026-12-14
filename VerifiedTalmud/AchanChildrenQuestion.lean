import VerifiedTalmud.Catalog
/-! 44a:8. The flags record a person’s sin and that person’s punishment. Achan is the one who sinned. The difficulty concerns his sons and daughters only. -/
namespace Talmud.AchanChildrenQuestion
open Catalog

def words : List String := ["אמר", "ליה", "ריש", "גלותא", "לרב", "הונא", "כתיב", "(יהושע", "ז,", "כד)", "ויקח", "יהושע", "את", "עכן", "בן", "זרח", "ואת", "הכסף", "ואת", "האדרת", "ואת", "לשון", "הזהב", "ואת", "בניו", "ואת", "בנותיו", "ואת", "שורו", "ואת", "חמורו", "ואת", "צאנו", "ואת", "אהלו", "ואת", "כל", "אשר", "לו", "אם", "הוא", "חטא", "בניו", "ובנותיו", "מה", "חטאו"]

abbrev puzzling (sinned punished : Bool) := !sinned && punished

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 4).take 2 = ["לרב", "הונא"]) else
  if p = «joshua» then decide ((words.drop 11).take 1 = ["יהושע"]) else
  if p = «achan» then decide ((words.drop 13).take 1 = ["עכן"]) else
  false

theorem textualCase (s p : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «joshua» = true ∧
     inPassage «achan» = true ∧
     (words.drop 39).take 7 = ["אם", "הוא", "חטא", "בניו", "ובנותיו", "מה", "חטאו"]) ∧
    (puzzling s p = true ↔ s = false ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «joshua» = true ∧
     inPassage «achan» = true ∧
     (words.drop 10).take 6 = ["ויקח", "יהושע", "את", "עכן", "בן", "זרח"]) ∧
    (puzzling true p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.AchanChildrenQuestion
