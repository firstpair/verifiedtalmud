import VerifiedTalmud.Catalog
/-! 4a:8. Topics: 0 the clause on awareness, 1 liability to lashes. The Gemara recalls that the clause on awareness is Rabbi Yishmael’s view; the model records that it does not fit Rabbi Akiva. ר"ע is Rabbi Akiva. On the reading that the mishna concerns lashes, it could be Rabbi Akiva’s as well; the Gemara goes on to reject that reading. -/
namespace Talmud.AwarenessesAndLashes
open Catalog

def words : List String := ["הא", "לאו", "הכי", "קיימא", "כר\"ע", "קשיא", "ידיעות", "לאו", "אמרת", "רבי", "ישמעאל", "היא", "ולמלקות", "ר\"ע", "נמי", "ולמלקות"]

abbrev fits (topic : Nat) (akivaView : Bool) : Bool := topic == 1 || !akivaView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 9).take 2 = ["רבי", "ישמעאל"]) else
  if p = «rabbi-akiva» then decide ((words.drop 13).take 1 = ["ר\"ע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 6).take 6 = ["ידיעות", "לאו", "אמרת", "רבי", "ישמעאל", "היא"]) ∧
    (fits 0 false = true ∧ fits 0 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 13).take 3 = ["ר\"ע", "נמי", "ולמלקות"]) ∧
    (fits 1 a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AwarenessesAndLashes
