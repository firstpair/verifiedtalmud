import VerifiedTalmud.Catalog
/-! 22b:3. They are not like the banners in the desert, which were level and passable by many; the flags mark level ground and through traffic. Rabbi Yoḥanan’s: Ravin reports it, or in the other version Rabbi Abbahu does. Anyone the model marks as the source is Rabbi Yoḥanan; Rabbi Abbahu is not named in Lean because he appears only in the alternative version. -/
namespace Talmud.AscentsAndDescentsOfEretzYisrael
open Catalog

def words : List String := ["איתמר", "נמי", "כי", "אתא", "רבין", "א\"ר", "יוחנן", "ואמרי", "לה", "א\"ר", "אבהו", "א\"ר", "יוחנן", "מעלות", "ומורדות", "שבארץ", "ישראל", "אין", "חייבין", "עליהן", "משום", "רה\"ר", "לפי", "שאינן", "כדגלי", "מדבר"]

abbrev publicDomain (level throughTraffic : Bool) : Bool := level && throughTraffic
abbrev source (p : Person) : Bool := decide (p = «rabbi-yochanan-b-napacha»)

def inPassage (p : Person) : Bool :=
  if p = «ravin» then decide ((words.drop 4).take 1 = ["רבין"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «ravin» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 17).take 9 = ["אין", "חייבין", "עליהן", "משום", "רה\"ר", "לפי", "שאינן", "כדגלי", "מדבר"]) ∧
    (publicDomain false t = false ∧ publicDomain true true = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «ravin» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 6 = ["ואמרי", "לה", "א\"ר", "אבהו", "א\"ר", "יוחנן"]) ∧
    (∀ p : Person, source p = true → p = «rabbi-yochanan-b-napacha») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.AscentsAndDescentsOfEretzYisrael
