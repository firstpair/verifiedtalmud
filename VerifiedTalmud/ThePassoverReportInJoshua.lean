import VerifiedTalmud.Catalog
/-! 71b:12. The opening question negates observance. The closing citation from Joshua uses an affirmative plural verb. Read the report minimally as existence of participants. This excludes total nonobservance even without a claim about every individual. -/
namespace Talmud.ThePassoverReportInJoshua
open Catalog

def words : List String := ["ודלמא", "לא", "עבוד", "פסח", "כלל", "לא", "ס\"ד", "דכתיב", "(יהושע", "ה,", "י)", "ויעשו", "את", "הפסח"]

abbrev opening159 := (words.drop 1).take 3
abbrev none159 (participants : Nat) := participants = 0

def inPassage (p : Person) : Bool :=
  if p = «joshua» then decide ((words.drop 8).take 1 = ["(יהושע"]) else
  false

theorem textualCase  :
    (inPassage «joshua» = true ∧
     (words.drop 0).take 5 = ["ודלמא", "לא", "עבוד", "פסח", "כלל"] ∧
     (words.drop 7).take 7 = ["דכתיב", "(יהושע", "ה,", "י)", "ויעשו", "את", "הפסח"]) ∧
    (opening159 = ["לא","עבוד","פסח"] ∧ words.drop (words.length - 3) = ["ויעשו","את","הפסח"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n m : Nat) :
    (inPassage «joshua» = true ∧
     (words.drop 11).take 3 = ["ויעשו", "את", "הפסח"]) ∧
    (0 < n → ¬ none159 (n+m)) := by
  refine ⟨by decide, ?_⟩
  unfold none159
  omega

end Talmud.ThePassoverReportInJoshua
