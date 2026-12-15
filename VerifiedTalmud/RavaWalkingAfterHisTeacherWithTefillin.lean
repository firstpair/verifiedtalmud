import VerifiedTalmud.Catalog
/-! 23b:1. The flags mark that he held a book of aggada and that he held tefillin. As Rava relates, he handed them the book of aggada but kept the tefillin. The teacher (ר"נ) is not identified here. The flags mark that the Sages permitted carrying them there and that he carried them. Since the Sages permitted them, they protect the one who carries them. -/
namespace Talmud.RavaWalkingAfterHisTeacherWithTefillin
open Catalog

def words : List String := ["ננטרן", "אמר", "רבא", "כי", "הוה", "אזלינן", "בתריה", "דר\"נ", "כי", "הוה", "נקיט", "ספרא", "דאגדתא", "יהיב", "לן", "כי", "הוה", "נקיט", "תפילין", "לא", "יהיב", "לן", "אמר", "הואיל", "ושרונהו", "רבנן", "ננטרן"]

abbrev handsOver (p : Person) (aggadaBook tefillin : Bool) : Bool := decide (p = «rava») && aggadaBook && !tefillin
abbrev protects (permitted carried : Bool) : Bool := permitted && carried

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (a t : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 8).take 14 = ["כי", "הוה", "נקיט", "ספרא", "דאגדתא", "יהיב", "לן", "כי", "הוה", "נקיט", "תפילין", "לא", "יהיב", "לן"]) ∧
    (handsOver «rava» a t = true ↔ a = true ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases t <;> decide

theorem consequence (p c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 22).take 5 = ["אמר", "הואיל", "ושרונהו", "רבנן", "ננטרן"]) ∧
    (protects p c = true ↔ p = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases c <;> decide

end Talmud.RavaWalkingAfterHisTeacherWithTefillin
