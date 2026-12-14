import VerifiedTalmud.Catalog
/-! 34a:10–11. The flag marks a second blemish that arose by itself after the owner notched the ear. The Gemara goes on to question whether the penalty is really permanent. The model states the Mishnah as it stands. -/
namespace Talmud.NotchedFirstbornPenalty
open Catalog

def paragraph10 : List String := ["מתני׳", "הצורם", "אוזן", "בבכור", "הרי", "זה", "לא", "ישחוט", "עולמית", "דברי", "רבי", "אליעזר", "וחכמים", "אומרים", "נולד", "בו", "מום", "אחר", "ישחוט", "עליו:"]
def paragraph11 : List String := ["גמ׳", "ומי", "קניס", "רבי", "אליעזר", "לעולם", "ורמינהי", "מי", "שהיתה", "לו", "בהרת"]

def words : List String := paragraph10 ++ paragraph11
abbrev eliezerAllows (_later : Bool) := false
abbrev sagesAllow (later : Bool) := later

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 11).take 1 = ["אליעזר"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 1).take 8 = ["הצורם", "אוזן", "בבכור", "הרי", "זה", "לא", "ישחוט", "עולמית"]) ∧
    (eliezerAllows n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 14).take 6 = ["נולד", "בו", "מום", "אחר", "ישחוט", "עליו:"] ∧
     (words.drop 21).take 5 = ["ומי", "קניס", "רבי", "אליעזר", "לעולם"]) ∧
    (eliezerAllows n ≠ sagesAllow n ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.NotchedFirstbornPenalty
