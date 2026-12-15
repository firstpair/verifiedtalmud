import VerifiedTalmud.Catalog
/-! 39a:1. Rabbi Eliezer derives outside from inside; Rabbi Yosei says even inside we do not say that one intends and another performs. The flags mark Rabbi Eliezer’s derivation and that the slaughterer himself intended. Rabbi Eliezer, the Tanna Rabbi Eliezer ben Hyrcanus; anyone the model marks as deriving it so is he. Rabbi Yosei is the Tanna Rabbi Yose ben Ḥalafta. -/
namespace Talmud.OutsideFromInsideAndOneIntendsAnotherWorks
open Catalog

def words : List String := ["לא", "ילפינן", "ואתא", "רבי", "אליעזר", "למימר", "ילפינן", "חוץ", "מפנים", "ואתא", "רבי", "יוסי", "למימר", "אפילו", "בפנים", "נמי", "זה", "מחשב", "וזה", "עובד", "לא", "אמרינן"]

abbrev disqualifies (eliezerView sameWorker : Bool) : Bool := eliezerView && sameWorker
abbrev derives (p : Person) : Bool := decide (p = «rabbi-eliezer-b-hyrcanus»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 2).take 3 = ["ואתא", "רבי", "אליעזר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 9).take 3 = ["ואתא", "רבי", "יוסי"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 13).take 9 = ["אפילו", "בפנים", "נמי", "זה", "מחשב", "וזה", "עובד", "לא", "אמרינן"]) ∧
    (disqualifies true true = true ∧ disqualifies e false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 2).take 7 = ["ואתא", "רבי", "אליעזר", "למימר", "ילפינן", "חוץ", "מפנים"]) ∧
    (∀ p : Person, derives p = true → p = «rabbi-eliezer-b-hyrcanus») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.OutsideFromInsideAndOneIntendsAnotherWorks
