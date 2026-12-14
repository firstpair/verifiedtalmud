import VerifiedTalmud.Catalog
/-! 55b:6. Yes. The first flag marks a shut door, the second an entrance covered only by a curtain, which is like an open entrance. -/
namespace Talmud.CurtainAndTheSanctuaryEntrance
open Catalog

def words : List String := ["פשיטא", "מוגף", "כנעול", "דמי", "וילון", "מאי", "א\"ר", "זירא", "הוא", "עצמו", "אין", "נעשה", "אלא", "כפתח", "פתוח"]

abbrev entranceClosed (doorShut curtainOnly : Bool) := doorShut && !curtainOnly

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 7).take 3 = ["זירא", "הוא", "עצמו"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     (words.drop 1).take 3 = ["מוגף", "כנעול", "דמי"]) ∧
    (entranceClosed true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 8).take 7 = ["הוא", "עצמו", "אין", "נעשה", "אלא", "כפתח", "פתוח"]) ∧
    (entranceClosed d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.CurtainAndTheSanctuaryEntrance
