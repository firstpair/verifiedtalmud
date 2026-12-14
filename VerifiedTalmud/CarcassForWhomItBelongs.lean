import VerifiedTalmud.Catalog
/-! 53b:8–10. The first flag marks a disqualified consecrated ox, whose carcass belongs to no one. The second selects the reading of the verse that Rava adopts. On the other reading the verse only says who keeps the carcass, so the pit owner would be liable. Rava first raised it as a question and then resolved it. -/
namespace Talmud.CarcassForWhomItBelongs
open Catalog

def paragraph8 : List String := ["מאי", "טעמא", "אמר", "קרא", "(שמות", "כא,", "לד)", "והמת", "יהיה", "לו", "במי", "שהמת", "שלו", "יצא", "זה", "שאין", "המת", "שלו"]
def paragraph9 : List String := ["למימרא", "דפשיטא", "ליה", "לרבא", "והא", "מיבעיא", "בעי", "ליה", "לרבא", "דבעי", "רבא", "שור", "פסולי", "המוקדשין", "שנפל", "לבור", "מהו", "האי", "והמת", "יהיה", "לו", "במי", "שהמת", "שלו", "יצא", "זה", "שאין", "המת", "שלו", "או", "דילמא", "והמת", "יהיה", "לו", "לבעלים", "מטפלין", "בנבילה", "הוא", "דאתא"]
def paragraph10 : List String := ["בתר", "דבעיא", "הדר", "פשטה"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev carcassHis (disqualifiedConsecrated : Bool) : Bool := !disqualifiedConsecrated
abbrev liable (carcassIsHis firstReading : Bool) : Bool := carcassIsHis || !firstReading

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 28).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 10).take 8 = ["במי", "שהמת", "שלו", "יצא", "זה", "שאין", "המת", "שלו"]) ∧
    (liable (carcassHis true) true = false ∧ liable (carcassHis false) true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 47).take 10 = ["או", "דילמא", "והמת", "יהיה", "לו", "לבעלים", "מטפלין", "בנבילה", "הוא", "דאתא"] ∧
     (words.drop 57).take 4 = ["בתר", "דבעיא", "הדר", "פשטה"]) ∧
    (liable false false = true ∧ liable false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CarcassForWhomItBelongs
