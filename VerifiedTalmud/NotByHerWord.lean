import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 16a:7. A true flag selects Rabbi Yehoshua’s view. The abbreviated names refer to Rabban Gamliel and Rabbi Eliezer. The flag records that the pregnancy is evident. The paragraph denies an alternative claim in that case. -/
namespace Talmud.NotByHerWord
open Catalog

def words : List String := ["אהייא", "אילימא", "אהא", "היתה", "מעוברת", "ואמרו", "לה", "מה", "טיבו", "של", "עובר", "זה", "מאיש", "פלוני", "וכהן", "הוא", "ר\"ג", "ור\"א", "אומרים", "נאמנת", "רבי", "יהושע", "אומר", "לא", "מפיה", "אנו", "חיין", "התם", "מאי", "מגו", "איכא", "הרי", "כריסה", "בין", "שיניה"]

abbrev believed (yehoshua : Bool) := !yehoshua
abbrev hasMigo (visible : Bool) := !visible

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 21).take 1 = ["יהושע"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 16).take 1 = ["ר\"ג"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 17).take 1 = ["ור\"א"]) else
  false

theorem textualCase (y : Bool) :
    (participant «rabban-gamliel» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    ((inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 20).take 7 = ["רבי", "יהושע", "אומר", "לא", "מפיה", "אנו", "חיין"]) ∧
    (believed y = false ↔ y = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (v : Bool) :
    (participant «rabban-gamliel» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    ((inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 27).take 8 = ["התם", "מאי", "מגו", "איכא", "הרי", "כריסה", "בין", "שיניה"]) ∧
    (hasMigo v = true ↔ v = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.NotByHerWord
