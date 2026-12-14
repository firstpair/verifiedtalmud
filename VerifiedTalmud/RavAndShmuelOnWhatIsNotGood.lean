import VerifiedTalmud.Catalog
/-! 31a:13–14. The flags select Rav’s view rather than Shmuel’s, mark one who litigates by power of attorney, and mark one who buys a field under dispute. Rav Pappa excludes a king; Rav Aḥa bar Ya’akov excludes a dice player, and all the more so a king. -/
namespace Talmud.RavAndShmuelOnWhatIsNotGood
open Catalog

def paragraph13 : List String := ["(יחזקאל", "יח,", "יח)", "ואשר", "לא", "טוב", "עשה", "בתוך", "עמיו", "רב", "אמר", "זה", "הבא", "בהרשאה", "ושמואל", "אמר", "זה", "הלוקח", "שדה", "שיש", "עליה", "עסיקין:"]
def paragraph14 : List String := ["אינה", "נוהגת", "אלא", "בראוין", "להעיד", "כו':", "לאפוקי", "מאי", "אמר", "רב", "פפא", "לאפוקי", "מלך", "ורב", "אחא", "בר", "יעקב", "אמר", "לאפוקי", "משחק", "בקוביא"]

def words : List String := paragraph13 ++ paragraph14
abbrev notGood (ravView authorized boughtContested : Bool) : Bool := if ravView then authorized else boughtContested
abbrev excluded (pappaView king diceGambler : Bool) : Bool := if pappaView then king else (diceGambler || king)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 9).take 1 = ["רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 14).take 1 = ["ושמואל"]) else
  if p = «rav-pappa» then decide ((words.drop 32).take 1 = ["פפא"]) else
  if p = «rav-aha-b-yaakov» then decide ((words.drop 36).take 1 = ["אחא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 9).take 5 = ["רב", "אמר", "זה", "הבא", "בהרשאה"]) ∧
    (notGood true a b = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (k : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 33).take 10 = ["לאפוקי", "מלך", "ורב", "אחא", "בר", "יעקב", "אמר", "לאפוקי", "משחק", "בקוביא"]) ∧
    ((excluded true k false = true ↔ k = true) ∧ excluded false k true = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.RavAndShmuelOnWhatIsNotGood
