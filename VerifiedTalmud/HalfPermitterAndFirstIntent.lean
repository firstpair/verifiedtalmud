import VerifiedTalmud.Catalog
/-! 41b:9–10. First flag: the improper intent covered only half the permitting factor; second: the view of Rabbi Meir. The Rabbis deny piggul in that case; a full permitting factor suffices for everyone. First flag: an improper first intent; second: the later placement was made silently. Rabbi Meir holds that one who acts silently acts on his first intent, so the silent placement carries that intent. -/
namespace Talmud.HalfPermitterAndFirstIntent
open Catalog

def paragraph9 : List String := ["מני", "אילימא", "רבנן", "הא", "אמרי", "רבנן", "אין", "מפגלין", "בחצי", "מתיר", "אלא", "רבי", "מאיר"]
def paragraph10 : List String := ["ואי", "טעמא", "דרבי", "מאיר", "משום", "דמפגלין", "בחצי", "מתיר", "הוא", "אפילו", "כדקתני", "נמי", "לאו", "משום", "דקסבר", "כל", "העושה", "על", "דעת", "ראשונה", "הוא", "עושה"]

def words : List String := paragraph9 ++ paragraph10
abbrev piggul (halfOnly meirView : Bool) : Bool := !halfOnly || meirView
abbrev carriesIntent (firstIntent silentLater : Bool) : Bool := firstIntent && silentLater

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 11).take 2 = ["רבי", "מאיר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 3).take 7 = ["הא", "אמרי", "רבנן", "אין", "מפגלין", "בחצי", "מתיר"]) ∧
    (piggul true false = false ∧ piggul false m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 28).take 7 = ["כל", "העושה", "על", "דעת", "ראשונה", "הוא", "עושה"]) ∧
    (carriesIntent f true = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.HalfPermitterAndFirstIntent
