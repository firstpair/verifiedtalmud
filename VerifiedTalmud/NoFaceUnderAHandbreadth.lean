import VerifiedTalmud.Catalog
/-! 5a:11–12. One derives an object with a partial measure from another object the Torah measured, not from the frontplate or crown. The first flag is that the Torah gave the object a measure; the second that it gave the source a measure. There is no face less than a handbreadth, so the cover is a handbreadth thick. Measures are in handbreadths. -/
namespace Talmud.NoFaceUnderAHandbreadth
open Catalog

def paragraph11 : List String := ["אלא", "דנין", "דבר", "שנתנה", "בו", "תורה", "מדה", "מדבר", "שנתנה", "בו", "תורה", "מדה", "ואל", "יוכיחו", "ציץ", "וזר", "שלא", "נתנה", "בהן", "תורה", "מדה", "כלל"]
def paragraph12 : List String := ["רב", "הונא", "אמר", "מהכא", "(ויקרא", "טז,", "יד)", "על", "פני", "הכפורת", "קדמה", "ואין", "פנים", "פחות", "מטפח"]

def words : List String := paragraph11 ++ paragraph12
abbrev arkCoverThickness : Nat := 1
abbrev derivesFrom (toraGaveMeasure : Bool) (otherGaveMeasure : Bool) : Bool := toraGaveMeasure && otherGaveMeasure

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 22).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 1).take 11 = ["דנין", "דבר", "שנתנה", "בו", "תורה", "מדה", "מדבר", "שנתנה", "בו", "תורה", "מדה"]) ∧
    (derivesFrom true true = true ∧ derivesFrom t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (n : Nat) :
    (inPassage «rav-huna» = true ∧
     (words.drop 33).take 4 = ["ואין", "פנים", "פחות", "מטפח"]) ∧
    (arkCoverThickness = 1 ∧ arkCoverThickness + n ≥ 1 + n) := by
  refine ⟨by decide, ?_⟩
  unfold arkCoverThickness; omega

end Talmud.NoFaceUnderAHandbreadth
