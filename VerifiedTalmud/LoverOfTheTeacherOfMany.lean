import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 10a:18. The first flag marks love for a Torah scholar, the second that the scholar teaches a multitude. Whoever loves such a teacher has increase: sons who are scholars. The saying is given to the Rabbis, or some say to Rabba bar Mari. They set their eyes on Rava son of Rabba, a son of such increase. -/
namespace Talmud.LoverOfTheTeacherOfMany
open Catalog

def words : List String := ["ורבנן", "ואיתימא", "רבה", "בר", "מרי", "אמר", "מי", "אוהב", "בהמון", "לו", "תבואה", "כל", "האוהב", "(למלמד)", "בהמון", "לו", "תבואה", "יהבו", "ביה", "רבנן", "עינייהו", "ברבא", "בריה", "דרבה"]

abbrev increase (lovesScholar teachesMany : Bool) := lovesScholar && teachesMany

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-mari» then decide ((words.drop 2).take 3 = ["רבה", "בר", "מרי"]) else
  if p = «rava-son-of-rabbah» then decide ((words.drop 21).take 3 = ["ברבא", "בריה", "דרבה"]) else
  false

theorem textualCase (l m : Bool) :
    (inPassage «rabbah-b-mari» = true ∧
     inPassage «rava-son-of-rabbah» = true ∧
     (words.drop 8).take 3 = ["בהמון", "לו", "תבואה"]) ∧
    (increase l m = true ↔ (l = true ∧ m = true)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases m <;> decide

theorem consequence  :
    (inPassage «rabbah-b-mari» = true ∧
     inPassage «rava-son-of-rabbah» = true ∧
     (words.drop 17).take 7 = ["יהבו", "ביה", "רבנן", "עינייהו", "ברבא", "בריה", "דרבה"]) ∧
    (increase true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LoverOfTheTeacherOfMany
