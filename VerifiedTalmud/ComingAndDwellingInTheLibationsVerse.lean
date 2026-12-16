import VerifiedTalmud.Catalog
/-! 37a:16. The verse contains both coming and dwelling. The initial answer on 37b reads Rabbi Yishmael’s settlement rule as applying to that combination. When coming is present, either test agrees. The later discussion reexamines the scope of the teaching. -/
namespace Talmud.ComingAndDwellingInTheLibationsVerse
open Catalog

def words : List String := ["מכדי", "רבי", "ישמעאל", "אהיכא", "קאי", "אנסכים", "בנסכים"]

abbrev limit310 (coming dwelling : Bool) := coming && dwelling

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 1).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 0).take 6 = ["מכדי", "רבי", "ישמעאל", "אהיכא", "קאי", "אנסכים"]) ∧
    (limit310 true true = true ∧ limit310 false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 5).take 2 = ["אנסכים", "בנסכים"]) ∧
    (limit310 true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ComingAndDwellingInTheLibationsVerse
