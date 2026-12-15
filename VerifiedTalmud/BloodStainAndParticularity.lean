import VerifiedTalmud.Catalog
/-! 62b:1–3. He applies seven cleansing agents to it and so nullifies it. The first flag marks a blood stain, the second an owner particular about it. Purity depends on whether the owner is particular. -/
namespace Talmud.BloodStainAndParticularity
open Catalog

def paragraph1 : List String := ["אמר", "ליה", "רבי", "אבא", "לרב", "אשי", "מידי", "בקפידא", "תליא", "מילתא"]
def paragraph2 : List String := ["א\"ל", "אין", "דתניא", "רבי", "חייא", "אומר", "דם", "הנדה", "ודאי", "מעביר", "עליו", "ז'", "סמנין", "ומבטלו"]
def paragraph3 : List String := ["ואמאי", "הא", "דם", "נדה", "הוא", "אלמא", "בקפידא", "תליא", "מילתא", "ה\"נ", "בקפידא", "תליא", "מילתא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev cleansed (agents : Nat) (applied : Bool) : Bool := applied && agents ≥ 7
abbrev pure (bloodStain particular : Bool) : Bool := !bloodStain || !particular

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 0).take 4 = ["אמר", "ליה", "רבי", "אבא"]) else
  if p = «rav-ashi» then decide ((words.drop 4).take 2 = ["לרב", "אשי"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 13).take 2 = ["רבי", "חייא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 19).take 5 = ["מעביר", "עליו", "ז'", "סמנין", "ומבטלו"]) ∧
    (cleansed 7 true = true ∧ cleansed 6 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 7).take 3 = ["בקפידא", "תליא", "מילתא"]) ∧
    (pure true true = false ∧ pure true false = true ∧ pure false p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.BloodStainAndParticularity
