import VerifiedTalmud.Catalog
/-! 75b:1. The first flag marks a man whose testicle was pierced so that semen like a thread of pus issued, the second that children were later born to him. The case seems to show such a man can father children. The flags are as above. Rav told him to inquire where the children came from: the children of a pierced man raise suspicion, while an unharmed man’s children raise none. -/
namespace Talmud.PiercedAndTheChildren
open Catalog

def words : List String := ["וחרזיה", "סילוא", "בביצים", "ונפק", "מיניה", "כחוט", "דמוגלא", "ואוליד", "הא", "שלח", "שמואל", "לקמיה", "דרב", "ואמר", "ליה", "צא", "וחזר", "על", "בניו", "מאין", "הם"]

abbrev inquiryNeeded (pierced hadChildren : Bool) : Bool := pierced && hadChildren

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 9).take 2 = ["שלח", "שמואל"]) else
  if p = «rav» then decide ((words.drop 11).take 2 = ["לקמיה", "דרב"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 8 = ["וחרזיה", "סילוא", "בביצים", "ונפק", "מיניה", "כחוט", "דמוגלא", "ואוליד"]) ∧
    (inquiryNeeded true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 15).take 6 = ["צא", "וחזר", "על", "בניו", "מאין", "הם"]) ∧
    (inquiryNeeded false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.PiercedAndTheChildren
