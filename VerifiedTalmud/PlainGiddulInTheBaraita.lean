import VerifiedTalmud.Catalog
/-! 107a:12. The first flag marks the plain name Giddul, the second a patronymic. He teaches plain Giddul, without either patronymic. The first flag marks that the Sage is identified, the second two rulings to compare. One can set his rulings against each other only if it is known which Sage gave them. -/
namespace Talmud.PlainGiddulInTheBaraita
open Catalog

def words : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "אנא", "תנינא", "לה", "לא", "גידול", "בר", "מנשיא", "ולא", "גידול", "בר", "מניומי", "אלא", "גידול", "סתמא", "למאי", "נפקא", "מינה", "למירמא", "דידי'", "אדידיה:"]

abbrev teachesName (plainName patronymic : Bool) : Bool := plainName && !patronymic
abbrev contradictionPossible (sageKnown twoRulings : Bool) : Bool := sageKnown && twoRulings

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 0).take 5 = ["אמר", "רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 8).take 8 = ["לא", "גידול", "בר", "מנשיא", "ולא", "גידול", "בר", "מניומי"]) ∧
    (teachesName true p = !p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (k : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 19).take 4 = ["למאי", "נפקא", "מינה", "למירמא"]) ∧
    (contradictionPossible k true = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.PlainGiddulInTheBaraita
