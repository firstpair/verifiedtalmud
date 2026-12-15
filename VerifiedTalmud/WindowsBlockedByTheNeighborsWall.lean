import VerifiedTalmud.Catalog
/-! 7a:6–8. The flags say the offer requires him to move out and that it keeps his light. Even an offer that keeps his light may be refused if he must move out while the house is rebuilt. Parties: 0 the builder, 1 the objector. In the case of the windows Rav Ḥama sides with the objector; in the case of the brothers, the one who builds on his own share is right. -/
namespace Talmud.WindowsBlockedByTheNeighborsWall
open Catalog

def paragraph6 : List String := ["אמר", "ליה", "סתרנא", "לה", "עד", "לארעא", "ובנינא", "לה", "ועבידנא", "לך", "כווי", "בגוה", "אמר", "ליה", "חדא", "אשיתא", "חדתא", "בכוליה", "ביתא", "עתיקא", "לא", "קיימא", "אמר", "ליה", "סתרנא", "לה", "לכוליה", "ביתא", "ובנינא", "לך", "כווי", "בבנינא", "אמר", "ליה", "לית", "לי", "דוכתא", "למידר", "בה", "אמר", "ליה", "אגירנא", "לך", "דוכתא", "אמר", "ליה", "לא", "טרחנא", "אמר", "רב", "חמא", "בדין", "קא", "מעכב"]
def paragraph7 : List String := ["היינו", "הך", "והא", "תו", "למה", "לי", "הא", "קמ\"ל", "דאע\"ג", "דלא", "משתמש", "אלא", "תיבנא", "ובי", "ציבי", "בעלמא"]
def paragraph8 : List String := ["הנהו", "בי", "תרי", "אחי", "דפלגי", "בהדי", "הדדי", "חד", "מטייה", "אספלידא", "וחד", "מטייה", "תרביצא", "אזל", "ההוא", "דמטייה", "תרביצא", "וקא", "בני", "אשיתא", "אפומא", "דאספלידא", "אמר", "ליה", "קא", "מאפלת", "עלי", "אמר", "ליה", "בדידי", "קא", "בנינא", "אמר", "רב", "חמא", "בדין", "קאמר", "ליה"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev mustAccept (needsMove keepsLight : Bool) : Bool := keepsLight && !needsMove
abbrev rightParty (p : Person) (c : Nat) : Nat := if p = «rav-hama» then (if c == 6 then 1 else 0) else 2

def inPassage (p : Person) : Bool :=
  if p = «rav-hama» then decide ((words.drop 49).take 2 = ["רב", "חמא"]) else
  false

theorem textualCase  :
    (inPassage «rav-hama» = true ∧
     (words.drop 32).take 7 = ["אמר", "ליה", "לית", "לי", "דוכתא", "למידר", "בה"]) ∧
    (mustAccept true true = false ∧ mustAccept false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-hama» = true ∧
     (words.drop 97).take 11 = ["אמר", "ליה", "בדידי", "קא", "בנינא", "אמר", "רב", "חמא", "בדין", "קאמר", "ליה"]) ∧
    (rightParty «rav-hama» 6 = 1 ∧ rightParty «rav-hama» 8 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WindowsBlockedByTheNeighborsWall
