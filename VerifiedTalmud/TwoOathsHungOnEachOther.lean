import VerifiedTalmud.Catalog
/-! 28b:2–5. Each oath hangs on the other. The first flag marks deliberateness about the loaf itself, the second about the other loaf. With both in error, the condition was not knowingly triggered. When both are deliberate Rabbi Yoḥanan and Reish Lakish dispute; that case is not modeled. -/
namespace Talmud.TwoOathsHungOnEachOther
open Catalog

def paragraph2 : List String := ["תלאן", "זו", "בזו", "לא", "אוכל", "זו", "אם", "אוכל", "זו", "לא", "אוכל", "זו", "אם", "אוכל", "זו", "ואכל", "זו", "בזדון", "עצמה", "ובשגגת", "חבירתה", "וזו", "בזדון", "עצמה", "ובשגגת", "חבירתה", "פטור"]
def paragraph3 : List String := ["זו", "בשגגת", "עצמה", "ובזדון", "חבירתה", "וזו", "בשגגת", "עצמה", "ובזדון", "חבירתה", "חייב"]
def paragraph4 : List String := ["שתיהן", "בשוגג", "פטור"]
def paragraph5 : List String := ["שתיהן", "במזיד", "אשניה", "מיחייב", "אראשונה", "פלוגתא", "דרבי", "יוחנן", "וריש", "לקיש"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev liableOffering (ownDeliberate otherDeliberate : Bool) := !ownDeliberate && otherDeliberate

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 47).take 3 = ["דרבי", "יוחנן", "וריש"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 49).take 2 = ["וריש", "לקיש"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 27).take 11 = ["זו", "בשגגת", "עצמה", "ובזדון", "חבירתה", "וזו", "בשגגת", "עצמה", "ובזדון", "חבירתה", "חייב"]) ∧
    (liableOffering false o = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 38).take 3 = ["שתיהן", "בשוגג", "פטור"]) ∧
    (liableOffering o false = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.TwoOathsHungOnEachOther
