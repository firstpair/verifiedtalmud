import VerifiedTalmud.Catalog
/-! 41b:12–14. The baraita prompts prayer for mercy. The labels summarize external oppression, a troubling spirit and severe poverty. Count the distinct prompts, without claiming they exhaust reasons for prayer. Compare only the named categories in the two teachings. The second list concerns suffering understood as atonement. The edition renders the third item as pressure from creditors. -/
namespace Talmud.MercyAndTheTwoListsOfSuffering
open Catalog

def paragraph12 : List String := ["גמ׳", "ת\"ר", "ג'", "דברים", "מעבירין", "את", "האדם", "על", "דעתו", "ועל", "דעת", "קונו", "אלו", "הן", "עובדי", "כוכבים", "ורוח", "רעה", "ודקדוקי", "עניות"]
def paragraph13 : List String := ["למאי", "נפקא", "מינה", "למיבעי", "רחמי", "עלייהו"]
def paragraph14 : List String := ["ג'", "אין", "רואין", "פני", "גיהנם", "אלו", "הן", "דקדוקי", "עניות", "וחולי", "מעיין", "והרשות", "ויש", "אומרים", "אף", "מי", "שיש", "לו", "אשה", "רעה"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev mercy1458 := ["oppression","spirit","poverty"]
abbrev second1458 (extra : Bool) := ["poverty","illness","creditors"] ++ (if extra then ["marital distress"] else [])

theorem textualCase  :
    ((words.drop 14).take 6 = ["עובדי", "כוכבים", "ורוח", "רעה", "ודקדוקי", "עניות"] ∧
     (words.drop 23).take 3 = ["למיבעי", "רחמי", "עלייהו"]) ∧
    (mercy1458.length = 3 ∧ mercy1458.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    ((words.drop 33).take 13 = ["דקדוקי", "עניות", "וחולי", "מעיין", "והרשות", "ויש", "אומרים", "אף", "מי", "שיש", "לו", "אשה", "רעה"]) ∧
    (mercy1458.filter (fun s => (second1458 e).contains s) = ["poverty"]) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.MercyAndTheTwoListsOfSuffering
