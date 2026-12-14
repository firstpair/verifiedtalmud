import VerifiedTalmud.Catalog
/-! 14a:4–5. The first flag marks the opinion of Rabbi Yosei; the second, that the handles still serve a use. The handles are useful for turning the produce with a pitchfork. Without a use there is no impurity even for Rabbi Yosei. -/
namespace Talmud.HandlesFitForThePitchfork
open Catalog

def paragraph4 : List String := ["הכא", "נמי", "שבססן", "ממש", "אי", "הכי", "מאי", "טעמייהו", "דאחרים", "דאמור", "כרבי", "יוסי", "דתנן", "רבי", "יוסי", "מטמא"]
def paragraph5 : List String := ["האי", "מאי", "בשלמא", "התם", "טעמא", "דרבי", "יוסי", "חזיא", "לכדרבי", "שמעון", "בן", "לקיש", "דאמר", "רבי", "שמעון", "בן", "לקיש", "הואיל", "וראויות", "להופכן", "בעתר"]

def words : List String := paragraph4 ++ paragraph5
abbrev impure (followsYose useful : Bool) := followsYose && useful

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 12).take 4 = ["דתנן", "רבי", "יוסי", "מטמא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 30).take 4 = ["שמעון", "בן", "לקיש", "הואיל"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 12).take 4 = ["דתנן", "רבי", "יוסי", "מטמא"]) ∧
    (impure y true = true ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (u : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 33).take 4 = ["הואיל", "וראויות", "להופכן", "בעתר"]) ∧
    (impure true u = false ↔ u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.HandlesFitForThePitchfork
