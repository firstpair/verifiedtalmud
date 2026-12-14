import VerifiedTalmud.Catalog
/-! 8b:15. The first flag marks taking from the homeowner, the second giving to him; taking from one side and giving to the other is barred. The homeowner, the poor man and the one on the threshold make three. -/
namespace Talmud.ThreeOnTheThresholdExempt
open Catalog

def words : List String := ["אמר", "מר", "ובלבד", "שלא", "יטול", "מבעל", "הבית", "ונותן", "לעני", "מעני", "ונותן", "לבעל", "הבית", "ואם", "נטל", "ונתן", "שלשתן", "פטורין", "לימא", "תיהוי", "תיובתא", "דרבא", "דאמר", "רבא", "המעביר", "חפץ", "מתחילת", "ד'", "לסוף", "ד'", "ברשות", "הרבים", "אע\"פ", "שהעבירו"]

abbrev mayPassOnThreshold (fromOwner toOwner : Bool) := fromOwner == toOwner
abbrev exemptCount (tookAndGave : Bool) (persons : Nat) : Nat := if tookAndGave then persons else 0

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 23).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 2).take 7 = ["ובלבד", "שלא", "יטול", "מבעל", "הבית", "ונותן", "לעני"]) ∧
    (mayPassOnThreshold true true = true ∧ mayPassOnThreshold false false = true ∧ mayPassOnThreshold true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 13).take 5 = ["ואם", "נטל", "ונתן", "שלשתן", "פטורין"]) ∧
    (exemptCount true 3 = 3 ∧ exemptCount false 3 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeOnTheThresholdExempt
