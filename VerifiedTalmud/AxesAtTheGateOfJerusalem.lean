import VerifiedTalmud.Catalog
/-! 96b:2–3. Rava says the three hundred mule-loads of axes were all swallowed by one gate of Jerusalem. The first argument counts the loads sent, the second those the gate swallowed. One ax remained, and with its blunt end the gate opened. Whatever number n the gate swallowed, he held one more than that. -/
namespace Talmud.AxesAtTheGateOfJerusalem
open Catalog

def paragraph2 : List String := ["אמר", "רבא", "טעין", "תלת", "מאה", "כודנייתא", "נרגא", "דפרזלא", "דשליט", "בפרזלא", "שדר", "ליה", "נבוכדנצר", "לנבוזראדן", "כולהו", "בלעתינהו", "חד", "דשא", "דירושלם", "שנאמר", "(תהלים", "עד,", "ו)", "פתוחיה", "יחד", "בכשיל", "וכילפות", "יהלומון", "בעי", "למיהדר", "אמר", "מסתפינא", "דלא", "ליעבדו", "בי", "כי", "היכי", "דעבדו", "בסנחריב"]
def paragraph3 : List String := ["נפקא", "קלא", "ואמר", "שוור", "בר", "שוור", "נבוזראדן", "שוור", "דמטא", "זימנא", "דמקדשא", "חריב", "והיכלא", "מיקלי", "פש", "ליה", "חד", "נרגא", "אתא", "מחייה", "בקופא", "ואיפתח", "שנאמר", "(תהלים", "עד,", "ה)", "יודע", "כמביא", "למעלה", "בסבך", "עץ", "קרדומות"]

def words : List String := paragraph2 ++ paragraph3
abbrev usedUp (sent swallowed : Nat) : Bool := decide (swallowed ≥ sent)
abbrev axesLeft (carried swallowed : Nat) : Nat := carried - swallowed

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «nebuchadnezzar» then decide ((words.drop 10).take 3 = ["שדר", "ליה", "נבוכדנצר"]) else
  if p = «nebuzaradan» then decide ((words.drop 42).take 4 = ["שוור", "בר", "שוור", "נבוזראדן"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «nebuchadnezzar» = true ∧
     inPassage «nebuzaradan» = true ∧
     (words.drop 2).take 6 = ["טעין", "תלת", "מאה", "כודנייתא", "נרגא", "דפרזלא"]) ∧
    (usedUp 300 300 = true ∧ usedUp 300 299 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rava» = true ∧
     inPassage «nebuchadnezzar» = true ∧
     inPassage «nebuzaradan» = true ∧
     (words.drop 53).take 4 = ["פש", "ליה", "חד", "נרגא"]) ∧
    (axesLeft (n + 1) n = 1) := by
  refine ⟨by decide, ?_⟩
  unfold axesLeft
  omega

end Talmud.AxesAtTheGateOfJerusalem
