import VerifiedTalmud.Catalog
/-! 99b:21–23. The gap between the branches and the ground must be less than three handbreadths. Rav Huna son of Rav Yehoshua limits it to an area of two se’a. -/
namespace Talmud.TreeCanopyAndTwoSeah
open Catalog

def paragraph21 : List String := ["מתני׳", "אילן", "שהיה", "מיסך", "על", "הארץ", "אם", "אין", "נופו", "גבוה", "מן", "הארץ", "שלשה", "טפחים", "מטלטלים", "תחתיו"]
def paragraph22 : List String := ["שרשיו", "גבוהים", "מן", "הארץ", "ג'", "טפחים", "לא", "ישב", "עליהן:"]
def paragraph23 : List String := ["גמ׳", "א\"ר", "הונא", "בריה", "דרב", "יהושע", "אין", "מטלטלין", "בו", "יתר", "מבית", "סאתים", "מ\"ט"]

def words : List String := paragraph21 ++ paragraph22 ++ paragraph23
abbrev enclosed (gap limit : Nat) := decide (gap < limit)
abbrev mayCarry (enclosed : Bool) (areaInSeah : Nat) := enclosed && decide (areaInSeah ≤ 2)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 27).take 4 = ["הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 6).take 8 = ["אם", "אין", "נופו", "גבוה", "מן", "הארץ", "שלשה", "טפחים"]) ∧
    (enclosed 2 3 = true ∧ enclosed 3 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 31).take 6 = ["אין", "מטלטלין", "בו", "יתר", "מבית", "סאתים"]) ∧
    (mayCarry true 2 = true ∧ mayCarry true 3 = false ∧ mayCarry false 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TreeCanopyAndTwoSeah
