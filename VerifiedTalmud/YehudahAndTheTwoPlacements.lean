import VerifiedTalmud.Catalog
/-! 18b:12. Give each clause a reading of waving or setting down. If both acts must be covered, assigning setting down to the priest’s clause forces waving for the other. Requiring coverage alone leaves two assignments. The objection that both clauses mean setting down fails this test, but the test alone cannot choose which one means waving. -/
namespace Talmud.YehudahAndTheTwoPlacements
open Catalog

def words : List String := ["מאי", "רבי", "יהודה", "דתניא", "ר'", "יהודה", "אומר", "(דברים", "כו,", "י)", "והנחתו", "זו", "תנופה", "אתה", "אומר", "זו", "תנופה", "או", "אינו", "אלא", "הנחה", "ממש", "כשהוא", "אומר", "(דברים", "כו,", "ד)", "והניחו", "הרי", "הנחה", "אמור", "הא", "מה", "אני", "מקיים", "והנחתו", "זו", "תנופה"]

def covers (x y : Bool) := (x || y) && (!x || !y)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 3 = ["והנחתו", "זו", "תנופה"] ∧
     (words.drop 27).take 4 = ["והניחו", "הרי", "הנחה", "אמור"]) ∧
    (covers x false = true ↔ x = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 17).take 5 = ["או", "אינו", "אלא", "הנחה", "ממש"] ∧
     (words.drop 31).take 7 = ["הא", "מה", "אני", "מקיים", "והנחתו", "זו", "תנופה"]) ∧
    (([false,true].flatMap fun a => [false,true].map fun b => (a,b)).filter (fun p => covers p.1 p.2) = [(false,true),(true,false)]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YehudahAndTheTwoPlacements
