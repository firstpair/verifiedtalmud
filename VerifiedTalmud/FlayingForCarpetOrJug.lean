import VerifiedTalmud.Catalog
/-! 123a:3–6. The flags say whether he flays for a jug and whether the breast is flayed; the number counts handbreadths flayed beyond the start. Only flaying the breast ends it, however much else is flayed. -/
namespace Talmud.FlayingForCarpetOrJug
open Catalog

def paragraph3 : List String := ["ת\"ר", "ליגיון", "העובר", "ממקום", "למקום", "ונכנס", "לבית", "הבית", "טמא", "שאין", "לך", "כל", "ליגיון", "וליגיון", "שאין", "לו", "כמה", "קרקפלין", "ואל", "תתמה", "שהרי", "קרקפלו", "של", "ר'", "ישמעאל", "מונח", "בראש", "מלכים:"]
def paragraph4 : List String := ["מתני׳", "המפשיט", "בבהמה", "ובחיה", "בטהורה", "ובטמאה", "בדקה", "ובגסה"]
def paragraph5 : List String := ["לשטיח", "כדי", "אחיזה"]
def paragraph6 : List String := ["ולחמת", "עד", "שיפשיט", "את", "החזה"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
abbrev stillFlesh2230 (jug breastFlayed : Bool) (flayed : Nat) : Bool := if jug then !breastFlayed else decide (flayed < 1)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 23).take 2 = ["ר'", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 36).take 3 = ["לשטיח", "כדי", "אחיזה"]) ∧
    (stillFlesh2230 false false 0 = true ∧ stillFlesh2230 false false 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 39).take 5 = ["ולחמת", "עד", "שיפשיט", "את", "החזה"]) ∧
    (stillFlesh2230 true false 5 = true ∧ stillFlesh2230 true true 5 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FlayingForCarpetOrJug
