import VerifiedTalmud.Catalog
/-! 53b:11. Rabbi Zeira asks Rabbi Asi whether stains require a clean examination. The two Boolean answers represent requiring and dispensing with it. The report ends without an answer. A denial would be an explicit answer. -/
namespace Talmud.ZeirasUnansweredStainQuestion
open Catalog

def words : List String := ["בעי", "מיניה", "ר'", "זירא", "מר'", "אסי", "כתמים", "צריכין", "הפסק", "טהרה", "או", "לא", "אשתיק", "ולא", "א\"ל", "ולא", "מידי"]

abbrev reply127 : Option Bool := none
abbrev settles127 (answer : Bool) := reply127 = some answer

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 2).take 2 = ["ר'", "זירא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 6).take 6 = ["כתמים", "צריכין", "הפסק", "טהרה", "או", "לא"]) ∧
    (¬ settles127 a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     (words.drop 12).take 5 = ["אשתיק", "ולא", "א\"ל", "ולא", "מידי"]) ∧
    (reply127 = none ∧ reply127 ≠ some false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ZeirasUnansweredStainQuestion
