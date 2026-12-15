import VerifiedTalmud.Catalog
/-! 19b:16. The first flag says it is a year of second tithe, the second that he is in Jerusalem; second tithe is eaten in Jerusalem and poor tithe outside it, so it works when both hold or neither. The first flag says he is a priest, the second that he named teruma at the stem and the tithes on its sides; Rabbi Yose has him eat it. -/
namespace Talmud.PriestsFigOfUntithedProduce
open Catalog

def words : List String := ["מיתיבי", "רבי", "יוסי", "אומר", "כהן", "שעלתה", "בידו", "תאנה", "של", "טבל", "אמר", "תאנה", "זו", "תרומתה", "בעוקצה", "מעשר", "ראשון", "בצפונה", "ומעשר", "שני", "לדרומה", "והיא", "שנת", "מעשר", "שני", "והוא", "בירושלים", "או", "מעשר", "עני", "והוא", "בגבולין", "אכלה"]

abbrev titheReady (secondTitheYear inJerusalem : Bool) : Bool := (secondTitheYear && inJerusalem) || (!secondTitheYear && !inJerusalem)
abbrev eats (p : Person) (priest tithesNamed : Bool) : Bool := decide (p = «rabbi-yose-b-chalafta») && priest && tithesNamed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 1).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 21).take 11 = ["והיא", "שנת", "מעשר", "שני", "והוא", "בירושלים", "או", "מעשר", "עני", "והוא", "בגבולין"]) ∧
    (titheReady a b = true ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 11).take 4 = ["תאנה", "זו", "תרומתה", "בעוקצה"]) ∧
    (eats «rabbi-yose-b-chalafta» a b = true ↔ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.PriestsFigOfUntithedProduce
