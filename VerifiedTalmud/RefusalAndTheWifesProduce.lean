import VerifiedTalmud.Catalog
/-! 107a:10–11. Rav Pappa: if a married minor could refuse, the husband, knowing she may leave, would consume her produce; the first flag marks a married wife, the second that she may refuse. Reason 1 is the produce. Rava: a man does not bear the trouble of a wedding feast and then lose it, so a married girl may not refuse; Beit Hillel are content because the marriage becomes known. Reason 2 is the feast; with no marriage the husband consumes nothing. -/
namespace Talmud.RefusalAndTheWifesProduce
open Catalog

def paragraph10 : List String := ["רב", "פפא", "אמר", "טעמא", "דב\"ש", "משום", "פירי", "טעמא", "דב\"ה", "משום", "פירי", "טעמא", "דב\"ש", "משום", "פירי", "דאי", "אמרת", "נשואה", "תמאן", "שמיט", "ואכיל", "להו", "מינה", "דסוף", "סוף", "למיפק", "קיימא", "ובית", "הלל", "אדרבה", "כיון", "דאמרת", "תמאן", "אשבוחי", "משבח", "להו", "סבר", "דאי", "לא", "עייצי", "לה", "קרוביה", "ומפקי", "לה", "מיניה"]
def paragraph11 : List String := ["רבא", "אמר", "היינו", "טעמא", "דב\"ש", "שאין", "אדם", "טורח", "בסעודה", "ומפסידה", "וב\"ה", "תרוייהו", "ניחא", "להו", "כדי", "דליפוק", "עלייהו", "קלא", "דאישות:"]

def words : List String := paragraph10 ++ paragraph11
abbrev consumes (married refusable : Bool) : Bool := married && refusable
abbrev reasonOf (p : Person) : Nat := if p = «rav-pappa» then 1 else if p = «rava» then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 2 = ["רב", "פפא"]) else
  if p = «rava» then decide ((words.drop 45).take 1 = ["רבא"]) else
  false

theorem textualCase (m r : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 3).take 4 = ["טעמא", "דב\"ש", "משום", "פירי"]) ∧
    (reasonOf «rav-pappa» = 1 ∧ consumes m r = (m && r)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 50).take 5 = ["שאין", "אדם", "טורח", "בסעודה", "ומפסידה"]) ∧
    (reasonOf «rava» = 2 ∧ consumes false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RefusalAndTheWifesProduce
