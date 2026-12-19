import VerifiedTalmud.Catalog
/-! 95b:2. Three times. Saliva for each. -/
namespace Talmud.BlandSalivaEach
open Catalog

def words : List String := ["וכי", "תימא", "דמיבלע", "להו", "בהדי", "חד", "מסממנין", "והא", "צריך", "לכסכס", "שלש", "פעמים", "בכל", "אחד", "ואחד", "תנן", "אלא", "דמבלע", "להו", "ברוק", "תפל", "דאמר", "ריש", "לקיש", "רוק", "תפל", "צריך", "שיהא", "עם", "כל", "אחד", "ואחד:"]

abbrev each4817 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 22).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 7).take 5 = ["והא", "צריך", "לכסכס", "שלש", "פעמים"]) ∧
    (each4817 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 24).take 8 = ["רוק", "תפל", "צריך", "שיהא", "עם", "כל", "אחד", "ואחד:"]) ∧
    (each4817 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BlandSalivaEach
