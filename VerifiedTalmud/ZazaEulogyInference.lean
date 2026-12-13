import VerifiedTalmud.Catalog
/-! 25a:11. Infer the status of the day from the eulogy under the stated interpretive premise that a public eulogy would not take place on the sanctified new moon. -/
namespace Talmud.ZazaEulogyInference
open Catalog

def words : List String := ["ואותו", "היום", "מתה", "אמו", "של", "בן", "זזא", "והספידה", "ר\"ג", "הספד", "גדול", "לא", "מפני", "שראויה", "לכך", "אלא", "כדי", "שידעו", "העם", "שלא", "קידשו", "ב\"ד", "את", "החדש:"]

def respectsRule (sanctified eulogy : Prop) := sanctified → ¬ eulogy

def inPassage (p : Person) : Bool :=
  if p = «ben-zaza» then decide ((words.drop 5).take 2 = ["בן", "זזא"]) else
  if p = «rabban-gamliel» then decide ((words.drop 8).take 1 = ["ר\"ג"]) else
  false

theorem inference (s e : Prop) (rule : respectsRule s e) (observed : e) :
    (inPassage «ben-zaza» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 2).take 5 = ["מתה", "אמו", "של", "בן", "זזא"] ∧
     (words.drop 7).take 4 = ["והספידה", "ר\"ג", "הספד", "גדול"] ∧
     (words.drop 19).take 5 = ["שלא", "קידשו", "ב\"ד", "את", "החדש:"]) ∧
    (¬ s) := by
  refine ⟨by decide, ?_⟩
  exact fun hs => rule hs observed

theorem noConverse  :
    (inPassage «ben-zaza» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 16).take 3 = ["כדי", "שידעו", "העם"]) ∧
    (respectsRule True False ∧ respectsRule False False) := by
  refine ⟨by decide, ?_⟩
  exact ⟨fun _ => id, fun _ => id⟩

end Talmud.ZazaEulogyInference
