import VerifiedTalmud.Catalog
/-! 18a:1. The first flag says the paternity is uncertain, the second that the ruling follows Rabbi Eliezer. He must divorce her, the child is legitimate, and he brings a provisional guilt offering. It is Rabbi Eliezer’s, who obliges a provisional guilt offering in such doubt; without his view the baraita’s obligation does not follow. -/
namespace Talmud.DivorceAndProvisionalGuiltForTheDoubtfulChild
open Catalog

def words : List String := ["איתיביה", "ספק", "בן", "תשעה", "לראשון", "או", "בן", "שבעה", "לאחרון", "יוציא", "והולד", "כשר", "וחייב", "באשם", "תלוי", "הא", "מני", "רבי", "אליעזר", "היא"]

abbrev bringsProvisional (uncertain eliezerView : Bool) : Bool := uncertain && eliezerView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 17).take 3 = ["רבי", "אליעזר", "היא"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 9).take 6 = ["יוציא", "והולד", "כשר", "וחייב", "באשם", "תלוי"]) ∧
    (bringsProvisional true true = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (u : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 15).take 5 = ["הא", "מני", "רבי", "אליעזר", "היא"]) ∧
    (bringsProvisional u false = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.DivorceAndProvisionalGuiltForTheDoubtfulChild
