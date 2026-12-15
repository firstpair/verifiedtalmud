import VerifiedTalmud.Catalog
/-! 52a:14–15. The verse detached the pouring and made it a remainder mitzva: blood that is a remainder does not disqualify when it is not poured, while unpoured blood that is not a remainder would. The school of Rabbi Yishmael read “and the remainder shall be squeezed out” as a remainder; anyone the model marks as its source is Rabbi Yishmael. -/
namespace Talmud.RemainderOfTheBloodDoesNotDisqualify
open Catalog

def paragraph14 : List String := ["נתקו", "הכתוב", "לעשה", "ועשאו", "שירי", "מצוה", "לומר", "לך", "שירים", "אין", "מעכבין"]
def paragraph15 : List String := ["וסבר", "רבי", "ישמעאל", "מיצוי", "חטאת", "העוף", "מעכב", "והתנא", "דבי", "רבי", "ישמעאל", "(ויקרא", "ה,", "ט)", "והנשאר", "בדם", "ימצה", "והנשאר", "ימצה"]

def words : List String := paragraph14 ++ paragraph15
abbrev valid (poured remainder : Bool) : Bool := poured || remainder
abbrev teaches (p : Person) : Bool := decide (p = «rabbi-yishmael-b-elisha»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 19).take 3 = ["דבי", "רבי", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 8).take 3 = ["שירים", "אין", "מעכבין"]) ∧
    (valid false true = true ∧ valid false false = false ∧ valid true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 18).take 4 = ["והתנא", "דבי", "רבי", "ישמעאל"]) ∧
    (∀ p : Person, teaches p = true → p = «rabbi-yishmael-b-elisha») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.RemainderOfTheBloodDoesNotDisqualify
