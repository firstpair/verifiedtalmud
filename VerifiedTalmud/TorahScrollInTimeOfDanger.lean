import VerifiedTalmud.Catalog
/-! 91a:4–5. The first flag marks a time of danger, the second that they carried the Torah scroll from courtyard to roof and on to the enclosure. Carrying then proves the rule only if it was not a time of danger. A time of danger is no proof. -/
namespace Talmud.TorahScrollInTimeOfDanger
open Catalog

def paragraph4 : List String := ["אמר", "רבי", "יהודה", "מעשה", "בשעת", "הסכנה", "והיינו", "מעלין", "ס\"ת", "מחצר", "לגג", "ומגג", "לחצר", "ומחצר", "לקרפף", "לקרות", "בו"]
def paragraph5 : List String := ["אמרו", "לו", "אין", "שעת", "הסכנה", "ראיה:"]

def words : List String := paragraph4 ++ paragraph5
abbrev provesRule (dangerTime carried : Bool) := carried && !dangerTime

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 4 = ["אמר", "רבי", "יהודה", "מעשה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 5 = ["מעשה", "בשעת", "הסכנה", "והיינו", "מעלין"]) ∧
    (provesRule d true = !d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 17).take 5 = ["אמרו", "לו", "אין", "שעת", "הסכנה"]) ∧
    (provesRule true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TorahScrollInTimeOfDanger
