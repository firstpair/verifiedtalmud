import VerifiedTalmud.Catalog
/-! 100b:18. Removing only the third word of the four-word phrase produces the entire second phrase, preserving the order of the other attributes. After removing the conjunction from the missing word, its consonants are precisely those of the word the commentary names. -/
namespace Talmud.YohananAndTheMissingAttributeOfTheJudges
open Catalog

def words : List String := ["א\"ר", "שמואל", "בר", "נחמני", "א\"ר", "יוחנן", "כל", "אשה", "שתובעת", "בעלה", "לדבר", "מצוה", "הווין", "לה", "בנים", "שאפילו", "בדורו", "של", "משה", "לא", "היו", "כמותן", "דאילו", "בדורו", "של", "משה", "כתיב", "(דברים", "א,", "יג)", "הבו", "לכם", "אנשים", "חכמים", "ונבונים", "וידועים", "לשבטיכם", "וכתיב", "ואקח", "את", "ראשי", "שבטיכם", "אנשים", "חכמים", "וידועים", "ואילו", "נבונים", "לא", "אשכח"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def requested := (words.drop 32).take 4
def found := (words.drop 42).take 3

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 1).take 3 = ["שמואל", "בר", "נחמני"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 1 = ["יוחנן"]) else
  if p = «moses» then decide ((words.drop 18).take 1 = ["משה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «moses» = true ∧
     (words.drop 30).take 6 = ["הבו", "לכם", "אנשים", "חכמים", "ונבונים", "וידועים"] ∧
     (words.drop 38).take 7 = ["ואקח", "את", "ראשי", "שבטיכם", "אנשים", "חכמים", "וידועים"]) ∧
    (requested.take 2 ++ requested.drop 3 = found ∧ requested[2]? ≠ found[2]?) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «moses» = true ∧
     (words.drop 45).take 4 = ["ואילו", "נבונים", "לא", "אשכח"] ∧
     (words.drop 33).take 3 = ["חכמים", "ונבונים", "וידועים"]) ∧
    ((letters (requested[2]?.getD "")).tail = letters (((words.drop 46).take 1).headD "") ∧ requested.length = found.length + 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YohananAndTheMissingAttributeOfTheJudges
