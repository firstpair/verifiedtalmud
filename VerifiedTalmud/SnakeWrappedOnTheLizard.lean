import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 127a:16. The flags mark the snake and the great lizard. He saw a snake wrapped around a great lizard. After some days an arod emerged from between them; on this account it needs both parents. -/
namespace Talmud.SnakeWrappedOnTheLizard
open Catalog

def words : List String := ["אמר", "רב", "הונא", "בר", "תורתא", "פעם", "אחת", "הלכתי", "לוועד", "וראיתי", "נחש", "שהוא", "כרוך", "על", "הצב", "לימים", "יצא", "ערוד", "מביניהם"]

abbrev arodBorn (snake lizard : Bool) : Bool := snake && lizard

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-torta» then decide ((words.drop 1).take 4 = ["רב", "הונא", "בר", "תורתא"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rav-huna-b-torta» = true ∧
     (words.drop 10).take 5 = ["נחש", "שהוא", "כרוך", "על", "הצב"]) ∧
    (arodBorn true true = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (s l : Bool) :
    (inPassage «rav-huna-b-torta» = true ∧
     (words.drop 15).take 4 = ["לימים", "יצא", "ערוד", "מביניהם"]) ∧
    (arodBorn s false = false ∧ arodBorn false l = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases l <;> decide

end Talmud.SnakeWrappedOnTheLizard
