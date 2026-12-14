import VerifiedTalmud.Catalog
/-! 18b:13–14. Stage 0 is before betrothal, 1 the present marriage, 2 the time after a divorce, 3 a later remarriage. The flag says whether a stipulation may cover the later marriage, which is Rav Ashi’s question. The Mishnah excludes what came before betrothal and what happened after the divorce, and implies that he may stipulate about defilement after he takes her back. -/
namespace Talmud.StipulatingOnALaterMarriage
open Catalog

def paragraph13 : List String := ["בעי", "רב", "אשי", "מהו", "שיתנה", "אדם", "על", "נישואין", "האחרונים", "השתא", "מיהא", "לא", "אסירה", "ליה", "או", "דילמא", "זימנין", "דמגרש", "לה", "והדר", "מהדר", "לה"]
def paragraph14 : List String := ["ת\"ש", "הכל", "שוין", "שלא", "היה", "מתנה", "עמה", "לא", "על", "קודם", "שתתארס", "ולא", "על", "אחר", "שתתגרש", "נסתרה", "לאחד", "נטמאת", "ואח\"כ", "יחזירנה", "לא", "היה", "מתנה", "הא", "יחזירנה", "ותיטמא", "ה\"נ", "דמתני", "ש\"מ"]

def words : List String := paragraph13 ++ paragraph14
abbrev covered (stage : Nat) (laterMarriageCounts : Bool) : Bool := stage == 1 || (laterMarriageCounts && stage == 3)

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 4 = ["בעי", "רב", "אשי", "מהו"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 3).take 6 = ["מהו", "שיתנה", "אדם", "על", "נישואין", "האחרונים"]) ∧
    (covered 3 true = true ∧ covered 3 false = false ∧ covered 1 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 45).take 3 = ["הא", "יחזירנה", "ותיטמא"]) ∧
    (covered 0 true = false ∧ covered 2 true = false ∧ covered 3 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StipulatingOnALaterMarriage
