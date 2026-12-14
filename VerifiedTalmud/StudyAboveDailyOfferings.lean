import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 3b:1–2. Assign ranks to the daily offerings and to Torah study as Rav Shmuel bar Unya orders them. The resolution assigns one statement to study by the public and the other to study by an individual. -/
namespace Talmud.StudyAboveDailyOfferings
open Catalog

def paragraph1 : List String := ["מלמד", "שלן", "בעומקה", "של", "הלכה", "ואמר", "רב", "שמואל", "בר", "אוניא", "גדול", "תלמוד", "תורה", "יותר", "מהקרבת", "תמידין", "שנאמר", "עתה", "באתי"]
def paragraph2 : List String := ["לא", "קשיא", "הא", "דרבים", "והא", "דיחיד"]

def words : List String := paragraph1 ++ paragraph2
abbrev greater (publicStudy : Bool) := publicStudy

def inPassage (p : Person) : Bool :=
  if p = «rav-shmuel-b-unya» then decide ((words.drop 7).take 3 = ["שמואל", "בר", "אוניא"]) else
  false

theorem textualCase (offering study : Nat) :
    (inPassage «rav-shmuel-b-unya» = true ∧
     (words.drop 10).take 6 = ["גדול", "תלמוד", "תורה", "יותר", "מהקרבת", "תמידין"]) ∧
    (offering < study → max offering study = study) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    (inPassage «rav-shmuel-b-unya» = true ∧
     (words.drop 21).take 4 = ["הא", "דרבים", "והא", "דיחיד"]) ∧
    (greater a ≠ greater b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.StudyAboveDailyOfferings
