import VerifiedTalmud.Catalog
/-! 42b:4–5. He would not be insolent before either, so his partial admission is no restoring of a lost item; the Rabbis say he is insolent only before the son. The first flag is that the claim is made by the creditor himself; the second that Rabbi Eliezer ben Ya’akov’s view governs. He has two catalog entries and is left unlinked. There the son did not claim certainty; here he did. The first flag is that the son claims certainty; the second that the defendant counts as restoring a lost item. -/
namespace Talmud.InsolentBeforeTheSon
open Catalog

def paragraph4 : List String := ["ר'", "אליעזר", "בן", "יעקב", "סבר", "לא", "שנא", "בו", "ולא", "שנא", "בבנו", "אינו", "מעיז", "והלכך", "לאו", "משיב", "אבידה", "הוא", "ורבנן", "סברי", "בפניו", "הוא", "דאינו", "מעיז", "אבל", "בפני", "בנו", "מעיז", "ומדלא", "מעיז", "משיב", "אבידה", "הוא"]
def paragraph5 : List String := ["מי", "מצית", "מוקמת", "לה", "כרבי", "אליעזר", "בן", "יעקב", "הא", "קתני", "רישא", "מנה", "לאבא", "בידך", "אין", "לך", "בידי", "אלא", "חמשים", "דינר", "פטור", "מפני", "שמשיב", "אבידה", "הוא", "התם", "דלא", "אמר", "ברי", "לי", "הכא", "דאמר", "ברי", "לי"]

def words : List String := paragraph4 ++ paragraph5
abbrev restoresLostItem (beforeCreditor yaakovView : Bool) : Bool := beforeCreditor || !yaakovView
abbrev oathBySon (certain restorer : Bool) : Bool := certain && !restorer

theorem textualCase (y : Bool) :
    ((words.drop 5).take 8 = ["לא", "שנא", "בו", "ולא", "שנא", "בבנו", "אינו", "מעיז"]) ∧
    (restoresLostItem false true = false ∧ restoresLostItem true y = true ∧ restoresLostItem false false = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (r : Bool) :
    ((words.drop 58).take 9 = ["התם", "דלא", "אמר", "ברי", "לי", "הכא", "דאמר", "ברי", "לי"]) ∧
    (oathBySon true false = true ∧ oathBySon false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.InsolentBeforeTheSon
