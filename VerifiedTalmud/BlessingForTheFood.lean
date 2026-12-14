import VerifiedTalmud.Catalog
/-! 50a:8–9. The first flag marks that wording. The second marks a quorum of ten. With ten the divine name is mentioned, so the meaning is evident. -/
namespace Talmud.BlessingForTheFood
open Catalog

def paragraph8 : List String := ["א\"ר", "יוחנן", "ברוך", "שאכלנו", "משלו", "הרי", "זה", "ת\"ח", "על", "המזון", "שאכלנו", "הרי", "זה", "בור"]
def paragraph9 : List String := ["א\"ר", "הונא", "בריה", "דרב", "יהושע", "לא", "אמרן", "אלא", "בג'", "דליכא", "שם", "שמים", "אבל", "בעשרה", "דאיכא", "שם", "שמים", "מוכחא", "מילתא", "כדתנן", "כענין", "שהוא", "מברך", "כך", "עונין", "אחריו", "ברוך", "ה'", "אלהי", "ישראל", "אלהי", "הצבאות", "יושב", "הכרובים", "על", "המזון", "שאכלנו:"]

def words : List String := paragraph8 ++ paragraph9
abbrev ignorant (saysForTheFood ten : Bool) := saysForTheFood && !ten

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 15).take 4 = ["הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 8).take 6 = ["על", "המזון", "שאכלנו", "הרי", "זה", "בור"]) ∧
    (ignorant s false = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 26).take 7 = ["אבל", "בעשרה", "דאיכא", "שם", "שמים", "מוכחא", "מילתא"]) ∧
    (ignorant s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BlessingForTheFood
