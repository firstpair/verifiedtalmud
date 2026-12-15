import VerifiedTalmud.Catalog
/-! 11a:7. The school of Rabbi Yishmael says cucumbers are as hard on the body as swords; the Gemara limits that to large ones, while the small ones were on the table of Rabbi and Antoninus. The flags mark that cucumbers were eaten and that they were large. The teaching is from the school of Rabbi Yishmael, the Tanna Rabbi Yishmael ben Elisha; anyone the model marks as its source is he. -/
namespace Talmud.LargeCucumbersHarmTheBody
open Catalog

def words : List String := ["והא", "תנא", "דבי", "רבי", "ישמעאל", "למה", "נקרא", "שמן", "קישואין", "מפני", "שקשין", "לגופו", "של", "אדם", "כחרבות", "לא", "קשיא", "הא", "ברברבי", "הא", "בזוטרי:"]

abbrev harmful (eaten large : Bool) : Bool := eaten && large
abbrev taughtBy (p : Person) : Bool := decide (p = «rabbi-yishmael-b-elisha»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 3).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 9).take 6 = ["מפני", "שקשין", "לגופו", "של", "אדם", "כחרבות"]) ∧
    (harmful true true = true ∧ harmful e false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 0).take 5 = ["והא", "תנא", "דבי", "רבי", "ישמעאל"]) ∧
    (∀ p : Person, taughtBy p = true → p = «rabbi-yishmael-b-elisha») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.LargeCucumbersHarmTheBody
