import VerifiedTalmud.Catalog
/-! 84a:18. Compare adjacent four-word spans in the lament. The named person is the addressee. Check the textual order of the crying out, the request and the report of death without asserting causation. -/
namespace Talmud.TheRepeatedCallForBarLakish
open Catalog

def words : List String := ["הוה", "קא", "אזיל", "וקרע", "מאניה", "וקא", "בכי", "ואמר", "היכא", "את", "בר", "לקישא", "היכא", "את", "בר", "לקישא", "והוה", "קא", "צוח", "עד", "דשף", "דעתיה", "[מיניה]", "בעו", "רבנן", "רחמי", "עליה", "ונח", "נפשיה"]

abbrev call54 (offset : Nat) := (words.drop offset).take 4
abbrev position54 (w : String) := words.idxOf w

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 10).take 2 = ["בר", "לקישא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 8).take 8 = ["היכא", "את", "בר", "לקישא", "היכא", "את", "בר", "לקישא"]) ∧
    (call54 8 = ["היכא","את","בר","לקישא"] ∧ call54 12 = call54 8) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 16).take 7 = ["והוה", "קא", "צוח", "עד", "דשף", "דעתיה", "[מיניה]"] ∧
     (words.drop 23).take 6 = ["בעו", "רבנן", "רחמי", "עליה", "ונח", "נפשיה"]) ∧
    (position54 "צוח" < position54 "בעו" ∧ position54 "בעו" < position54 "ונח" ∧ position54 "ונח" < words.length) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheRepeatedCallForBarLakish
