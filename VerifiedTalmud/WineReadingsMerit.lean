import VerifiedTalmud.Catalog
/-! 70a:13–15. A true flag marks the drinker who merits. The paragraph before records the readings of Rabbi Yitzḥak and Rava on wine that reddens. Apply the same test to two people. The outcomes differ exactly when their merit differs. -/
namespace Talmud.WineReadingsMerit
open Catalog

def paragraph13 : List String := ["א\"ר", "יצחק", "מאי", "דכתיב", "(משלי", "כג,", "לא)", "אל", "תרא", "יין", "כי", "יתאדם", "אל", "תרא", "יין", "שמאדים", "פניהם", "של", "רשעים", "בעוה\"ז", "ומלבין", "פניהם", "לעוה\"ב", "רבא", "אמר", "אל", "תרא", "יין", "כי", "יתאדם", "אל", "תרא", "יין", "שאחריתו", "דם"]
def paragraph14 : List String := ["רב", "כהנא", "רמי", "כתיב", "תירש", "וקרינן", "תירוש", "זכה", "נעשה", "ראש", "לא", "זכה", "נעשה", "רש"]
def paragraph15 : List String := ["רבא", "רמי", "כתיב", "(תהלים", "קד,", "לא)", "ישמח", "וקרינן", "ישמח", "זכה", "משמחו", "לא", "זכה", "משממהו", "והיינו", "דאמר", "רבא", "חמרא", "וריחני", "פקחין"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev gladdens (merit : Bool) := merit

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 1).take 1 = ["יצחק"]) else
  if p = «rava» then decide ((words.drop 23).take 2 = ["רבא", "אמר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «rava» = true ∧
     (words.drop 42).take 7 = ["זכה", "נעשה", "ראש", "לא", "זכה", "נעשה", "רש"]) ∧
    (gladdens m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «rava» = true ∧
     (words.drop 58).take 5 = ["זכה", "משמחו", "לא", "זכה", "משממהו"]) ∧
    (gladdens a ≠ gladdens b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.WineReadingsMerit
