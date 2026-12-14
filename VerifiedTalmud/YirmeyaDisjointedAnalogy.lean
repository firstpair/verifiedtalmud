import VerifiedTalmud.Catalog
/-! 13b:11–12. As intent outside its place disqualifies a peace offering and removes it from piggul, so intent not for its sake, which disqualifies a sin offering, does too. The first flag says both intents disqualify, the second that they apply equally widely. רבי יוסי ברבי חנינא is the catalog’s rabbi-yose-b-chanina. Intent outside its place applies to every offering, intent not for its sake only to the Paschal offering and the sin offering, so the scopes differ. Counting the four kinds of offering in the comparison (burnt, peace, Paschal, sin), two are left out. -/
namespace Talmud.YirmeyaDisjointedAnalogy
open Catalog

def paragraph11 : List String := ["אמר", "רבי", "יוסי", "ברבי", "חנינא", "אין", "הכל", "משלמים", "למדו", "הואיל", "וחוץ", "למקומו", "פוסל", "בשלמים", "ושלא", "לשמו", "פוסל", "בחטאת", "מה", "חוץ", "למקומו", "הפוסל", "בשלמים", "מוציא", "מידי", "פיגול", "אף", "שלא", "לשמו", "הפוסל", "בחטאת", "מוציאה", "מידי", "פיגול"]
def paragraph12 : List String := ["א\"ר", "ירמיה", "מצדה", "תברא", "מה", "לחוץ", "למקומו", "הפוסל", "בשלמים", "שכן", "נוהג", "בכל", "הזבחים", "תאמר", "בשלא", "לשמו", "שאינו", "נוהג", "אלא", "בפסח", "וחטאת", "בלבד"]

def words : List String := paragraph11 ++ paragraph12
abbrev analogyHolds (bothDisqualify sameScope : Bool) : Bool := bothDisqualify && sameScope
abbrev scopeKinds (outsidePlace notForItsSake : Nat) : Nat := outsidePlace - notForItsSake

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 0).take 5 = ["אמר", "רבי", "יוסי", "ברבי", "חנינא"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 34).take 3 = ["א\"ר", "ירמיה", "מצדה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 18).take 16 = ["מה", "חוץ", "למקומו", "הפוסל", "בשלמים", "מוציא", "מידי", "פיגול", "אף", "שלא", "לשמו", "הפוסל", "בחטאת", "מוציאה", "מידי", "פיגול"]) ∧
    (analogyHolds true true = true ∧ analogyHolds false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 43).take 13 = ["שכן", "נוהג", "בכל", "הזבחים", "תאמר", "בשלא", "לשמו", "שאינו", "נוהג", "אלא", "בפסח", "וחטאת", "בלבד"]) ∧
    (analogyHolds true false = false ∧ scopeKinds 4 2 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YirmeyaDisjointedAnalogy
