import VerifiedTalmud.Catalog
/-! 35b:5–7. Preserve the parenthetical Rava and bracketed Rabba in sequence. The aligned reading assigns the objection to Rabba. Test only the direction from the offering to its parts. Rabba’s question proposes blocking that direction too. -/
namespace Talmud.RabbasObjectionFromTheExcludedPortions
open Catalog

def paragraph5 : List String := ["מותיב", "(רבא)", "[רבה]", "ואלו", "שאין", "מפגלין", "ואין", "מתפגלין", "צמר", "שבראשי", "כבשים", "ושער", "שבזקן", "תיישים", "והעור", "והרוטב", "והקיפה", "והאלל", "והמוראה", "והעצמות", "והגידין", "והקרנים", "והטלפים", "והשליל", "והשיליא", "וחלב", "המוקדשין", "וביצי", "תורין"]
def paragraph6 : List String := ["[כולן]", "לא", "מפגלין", "ולא", "מתפגלין", "ואין", "חייבין", "עליהן", "משום", "פיגול", "נותר", "וטמא", "והמעלה", "מהן", "בחוץ", "פטור"]
def paragraph7 : List String := ["מאי", "לאו", "לא", "מפגלין", "הזבח", "ולא", "מתפגלין", "מחמת", "זבח"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev objector := «rabbah-b-nachmani»
abbrev variants := (words.drop 1).take 2
abbrev affected (inherits offering : Bool) := inherits && offering

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 2).take 1 = ["[רבה]"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 0).take 3 = ["מותיב", "(רבא)", "[רבה]"] ∧
     (words.drop 23).take 2 = ["והשליל", "והשיליא"] ∧
     (words.drop 29).take 5 = ["[כולן]", "לא", "מפגלין", "ולא", "מתפגלין"]) ∧
    (objector = «rabbah-b-nachmani» ∧ variants = ["(רבא)","[רבה]"] ∧ "והשליל" ∈ paragraph5 ∧ "והשיליא" ∈ paragraph5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 45).take 9 = ["מאי", "לאו", "לא", "מפגלין", "הזבח", "ולא", "מתפגלין", "מחמת", "זבח"]) ∧
    (affected false o ≠ affected true o ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.RabbasObjectionFromTheExcludedPortions
