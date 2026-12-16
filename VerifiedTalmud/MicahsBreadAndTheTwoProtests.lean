import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 103b:16. The surrounding account identifies the man as Micah of Judges. The reply appeals to his hospitality. The rebuke contrasts failure to protest over the idol with protest for human honor. -/
namespace Talmud.MicahsBreadAndTheTwoProtests
open Catalog

def words : List String := ["בקשו", "מלאכי", "השרת", "לדוחפו", "אמר", "להן", "הקב\"ה", "הניחו", "לו", "שפתו", "מצויה", "לעוברי", "דרכים", "ועל", "דבר", "זה", "נענשו", "אנשי", "פלגש", "בגבעה", "אמר", "להן", "הקב\"ה", "בכבודי", "לא", "מחיתם", "על", "כבודו", "של", "בשר", "ודם", "מחיתם"]

abbrev protest466 (divine human : Bool) := !divine && human
abbrev defense466 := "bread for travelers"

def inPassage (p : Person) : Bool :=
  if p = «micah-of-judges» then decide ((words.drop 7).take 2 = ["הניחו", "לו"]) else
  false

theorem textualCase  :
    (inPassage «micah-of-judges» = true ∧
     (words.drop 0).take 4 = ["בקשו", "מלאכי", "השרת", "לדוחפו"] ∧
     (words.drop 7).take 6 = ["הניחו", "לו", "שפתו", "מצויה", "לעוברי", "דרכים"]) ∧
    (defense466 = "bread for travelers") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d h : Bool) :
    (inPassage «micah-of-judges» = true ∧
     (words.drop 23).take 9 = ["בכבודי", "לא", "מחיתם", "על", "כבודו", "של", "בשר", "ודם", "מחיתם"]) ∧
    (protest466 d h = true ↔ d = false ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases h <;> decide

end Talmud.MicahsBreadAndTheTwoProtests
