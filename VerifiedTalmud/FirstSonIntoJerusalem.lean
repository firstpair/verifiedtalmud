import VerifiedTalmud.Catalog
/-! 89a:15–17. The flags mark the head and the greater part of the body entering Jerusalem. The first flag marks that all the sons were registered from the start; the second selects Rabbi Yoḥanan, who reads the father’s words as encouragement. -/
namespace Talmud.FirstSonIntoJerusalem
open Catalog

def paragraph15 : List String := ["מתני׳", "האומר", "לבניו", "הריני", "שוחט", "את", "הפסח", "על", "מי", "שיעלה", "מכם", "ראשון", "לירושלים", "כיון", "שהכניס", "הראשון", "ראשו", "ורובו", "זכה", "בחלקו", "ומזכה", "את", "אחיו", "עמו:"]
def paragraph16 : List String := ["גמ׳", "ש\"מ", "יש", "ברירה"]
def paragraph17 : List String := ["א\"ר", "יוחנן", "כדי", "לזרזן", "במצות", "קאמר"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev wins (headIn mostIn : Bool) : Bool := headIn && mostIn
abbrev needsClarification (registeredFirst yochanan : Bool) : Bool := !(registeredFirst || yochanan)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 29).take 1 = ["יוחנן"]) else
  false

theorem textualCase (h m : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 7 = ["כיון", "שהכניס", "הראשון", "ראשו", "ורובו", "זכה", "בחלקו"]) ∧
    (wins h m = true ↔ (h = true ∧ m = true)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases m <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 30).take 4 = ["כדי", "לזרזן", "במצות", "קאמר"]) ∧
    (needsClarification r true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.FirstSonIntoJerusalem
