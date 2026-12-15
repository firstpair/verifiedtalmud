import VerifiedTalmud.Catalog
/-! 9a:9–10. Rava objects to Rav Ḥisda; anyone the model marks as objecting is Rava. Abimelech is known only from the verse. The death meant is at the hand of Heaven, as “from sinning against Me” shows; the flags mark a sin against God alone and the warning in a dream. -/
namespace Talmud.DeadManForTheWomanByHeaven
open Catalog

def paragraph9 : List String := ["איתיביה", "רבא", "לרב", "חסדא", "(בראשית", "כ,", "ג)", "הנך", "מת", "על", "האשה", "אשר", "לקחת", "מאי", "לאו", "בידי", "אדם"]
def paragraph10 : List String := ["לא", "בידי", "שמים", "דיקא", "נמי", "דכתיב", "(בראשית", "כ,", "ו)", "מחטוא", "לי"]

def words : List String := paragraph9 ++ paragraph10
abbrev objects (p : Person) : Bool := decide (p = «rava»)
abbrev deathBy (againstGodAlone toldInDream : Bool) : String := if againstGodAlone && toldInDream then "Heaven" else "court"

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["איתיביה", "רבא"]) else
  if p = «rav-chisda» then decide ((words.drop 2).take 2 = ["לרב", "חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 0).take 4 = ["איתיביה", "רבא", "לרב", "חסדא"]) ∧
    (∀ p : Person, objects p = true → p = «rava») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 17).take 3 = ["לא", "בידי", "שמים"]) ∧
    (deathBy true true = "Heaven" ∧ deathBy false true = "court") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DeadManForTheWomanByHeaven
