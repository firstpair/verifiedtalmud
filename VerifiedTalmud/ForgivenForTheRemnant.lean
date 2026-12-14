import VerifiedTalmud.Catalog
/-! 17a:15–16. The first flag marks that a man insists on his rights, the second that Heaven insists on its due against him. Measure for measure: since he did not insist, Heaven did not insist with him. The first flag marks one who makes himself like a remnant, the second that God bears his sin. Forgiveness is for the remnant, not for all the inheritance. -/
namespace Talmud.ForgivenForTheRemnant
open Catalog

def paragraph15 : List String := ["רב", "הונא", "בריה", "דרב", "יהושע", "חלש", "על", "רב", "פפא", "לשיולי", "ביה", "חזייה", "דחליש", "ליה", "עלמא", "אמר", "להו", "צביתו", "ליה", "זוודתא", "לסוף", "איתפח", "הוה", "מיכסיף", "רב", "פפא", "למיחזייה", "א\"ל", "מאי", "חזית", "אמר", "(ליה)", "אין", "הכי", "הוה", "ואמר", "להו", "הקב\"ה", "הואיל", "ולא", "מוקים", "במיליה", "לא", "תקומו", "בהדיה", "שנאמר", "נושא", "עון", "ועובר", "על", "פשע", "למי", "נושא", "עון", "לעובר", "פשע"]
def paragraph16 : List String := ["(מיכה", "ז,", "יח)", "לשארית", "נחלתו", "אמר", "רבי", "אחא", "בר", "חנינא", "אליה", "וקוץ", "בה", "לשארית", "נחלתו", "ולא", "לכל", "נחלתו"]

def words : List String := paragraph15 ++ paragraph16
abbrev measured (insistsOnRights heavenInsists : Bool) : Bool := insistsOnRights == heavenInsists
abbrev forgives (remnant bearsSin : Bool) : Bool := remnant && bearsSin

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 0).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) else
  if p = «rav-pappa» then decide ((words.drop 6).take 3 = ["על", "רב", "פפא"]) else
  if p = «rabbi-aha-b-rabbi-hanina» then decide ((words.drop 61).take 5 = ["אמר", "רבי", "אחא", "בר", "חנינא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rabbi-aha-b-rabbi-hanina» = true ∧
     (words.drop 38).take 7 = ["הואיל", "ולא", "מוקים", "במיליה", "לא", "תקומו", "בהדיה"]) ∧
    (measured false h = true ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rabbi-aha-b-rabbi-hanina» = true ∧
     (words.drop 69).take 5 = ["לשארית", "נחלתו", "ולא", "לכל", "נחלתו"]) ∧
    (forgives false b = false ∧ forgives true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.ForgivenForTheRemnant
