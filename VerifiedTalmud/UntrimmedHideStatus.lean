import VerifiedTalmud.Catalog
/-! 94a:4. A true flag means the planned trimming has been done. One criterion asks whether the item is fit for the category, the other whether it already receives impurity. -/
namespace Talmud.UntrimmedHideStatus
open Catalog

def words : List String := ["רבא", "אמר", "עוצבא", "דחשיב", "עלה", "לקצעה", "איכא", "בינייהו", "מ\"ד", "ראוי", "הא", "נמי", "ראויה", "מאן", "דאמר", "דבר", "המקבל", "טומאה", "הא", "לאו", "מקבלה", "טומאה", "עד", "דמקצע", "לה", "והתניא", "רבי", "שמעון", "בן", "מנסיא", "אומר", "עוצבא", "שחשב", "עליה", "לקצעה", "טהורה", "עד", "שיקציענה:"]

abbrev susceptible (trimmed : Bool) := trimmed
abbrev fitView (_trimmed : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["רבא", "אמר"]) else
  if p = «rabbi-shimon-b-menasya» then decide ((words.drop 27).take 3 = ["שמעון", "בן", "מנסיא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-shimon-b-menasya» = true ∧
     (words.drop 35).take 3 = ["טהורה", "עד", "שיקציענה:"]) ∧
    (susceptible t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-shimon-b-menasya» = true ∧
     (words.drop 2).take 6 = ["עוצבא", "דחשיב", "עלה", "לקצעה", "איכא", "בינייהו"]) ∧
    (fitView t ≠ susceptible t ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.UntrimmedHideStatus
