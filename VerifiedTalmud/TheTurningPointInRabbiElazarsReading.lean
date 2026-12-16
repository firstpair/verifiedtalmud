import VerifiedTalmud.Catalog
/-! 63a:5. Rabbi Elazar’s reading takes this time as a contrast and follows it with two parallel descriptions of kinship. The negative clause describes the earlier lack of ease. The phrase beginning with until names Eve at the turning point. -/
namespace Talmud.TheTurningPointInRabbiElazarsReading
open Catalog

def words : List String := ["וא\"ר", "אלעזר", "מאי", "דכתיב", "(בראשית", "ב,", "כג)", "זאת", "הפעם", "עצם", "מעצמי", "ובשר", "מבשרי", "מלמד", "שבא", "אדם", "על", "כל", "בהמה", "וחיה", "ולא", "נתקררה", "דעתו", "עד", "שבא", "על", "חוה"]

abbrev verse317 := (words.drop 7).take 6
abbrev turn317 := words.drop 20

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 1 = ["אלעזר"]) else
  if p = «adam» then decide ((words.drop 15).take 1 = ["אדם"]) else
  if p = «eve» then decide ((words.drop 26).take 1 = ["חוה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «adam» = true ∧
     inPassage «eve» = true ∧
     (words.drop 7).take 6 = ["זאת", "הפעם", "עצם", "מעצמי", "ובשר", "מבשרי"]) ∧
    (verse317.take 2 = ["זאת","הפעם"] ∧ verse317.drop 2 = ["עצם","מעצמי","ובשר","מבשרי"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «adam» = true ∧
     inPassage «eve» = true ∧
     (words.drop 20).take 7 = ["ולא", "נתקררה", "דעתו", "עד", "שבא", "על", "חוה"]) ∧
    (turn317.take 3 = ["ולא","נתקררה","דעתו"] ∧ turn317.drop 3 = ["עד","שבא","על","חוה"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTurningPointInRabbiElazarsReading
