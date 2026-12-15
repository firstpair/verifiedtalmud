import VerifiedTalmud.Catalog
/-! 70b:13–14. The baraita: one who cut both organs, or most of both, is not exiled. The model counts the organs cut and a doubt about how he died. Rabbi Hoshaya (rabbi-oshaya, whose Hebrew alias is רבי הושעיא) says we are concerned that the wind confused the victim or that he hastened his own death. The flags mark the two concerns. -/
namespace Talmud.ThroatSlitAndTheWindConcern
open Catalog

def paragraph13 : List String := ["אלא", "מעתה", "יהא", "גולה", "על", "ידו", "אלמה", "תניא", "שחט", "בו", "שנים", "או", "רוב", "שנים", "ה\"ז", "אינו", "גולה"]
def paragraph14 : List String := ["הא", "איתמר", "עלה", "א\"ר", "הושעיא", "חיישינן", "שמא", "הרוח", "בלבלתו", "אי", "נמי", "הוא", "קירב", "את", "מיתתו"]

def words : List String := paragraph13 ++ paragraph14
abbrev exiled (cutSimanim : Nat) (mayHaveHastened : Bool) : Bool := decide (2 ≤ cutSimanim) && !mayHaveHastened
abbrev concern (p : Person) (wind selfHastened : Bool) : Bool := decide (p = «rabbi-oshaya») && (wind || selfHastened)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((words.drop 21).take 1 = ["הושעיא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-oshaya» = true ∧
     (words.drop 8).take 6 = ["שחט", "בו", "שנים", "או", "רוב", "שנים"]) ∧
    (exiled 2 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w h : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     (words.drop 22).take 10 = ["חיישינן", "שמא", "הרוח", "בלבלתו", "אי", "נמי", "הוא", "קירב", "את", "מיתתו"]) ∧
    (concern «rabbi-oshaya» w h = (w || h) ∧ exiled 2 (concern «rabbi-oshaya» true h) = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases h <;> decide

end Talmud.ThroatSlitAndTheWindConcern
