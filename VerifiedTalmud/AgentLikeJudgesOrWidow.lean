import VerifiedTalmud.Catalog
/-! 100a:1. Take judges’ sales as standing when the error is small and a widow’s as void for any error. That background is assumed from the wider discussion. On this report the agent is like the widow. -/
namespace Talmud.AgentLikeJudgesOrWidow
open Catalog

def words : List String := ["רבא", "אמר", "ר\"נ", "שליח", "כדיינין", "רב", "שמואל", "בר", "ביסנא", "אמר", "ר\"נ", "כאלמנה"]

abbrev saleStands (likeJudges smallError : Bool) := likeJudges && smallError

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  if p = «rav-shmuel-b-bisna» then decide ((words.drop 6).take 3 = ["שמואל", "בר", "ביסנא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-shmuel-b-bisna» = true ∧
     (words.drop 3).take 2 = ["שליח", "כדיינין"]) ∧
    (saleStands true e = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-shmuel-b-bisna» = true ∧
     (words.drop 11).take 1 = ["כאלמנה"]) ∧
    (saleStands false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.AgentLikeJudgesOrWidow
