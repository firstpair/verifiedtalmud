import VerifiedTalmud.Catalog
/-! 40a:18–19, 40a:24–25, 40a:26–27. Rav Aḥa bar Ya’akov asks Rav Naḥman about taking a pledge. Compare the atonement analogy with its proposed restriction to personal acts. The dialogue leaves the rule unresolved. Follow Rav in assuming knowledge of a goring habit. For an ox valuable enough to cover half, the borrower’s allocation equals the innocuous amount, while the owner supplies the balance. If a collection reduces what can be returned, the owner demands restoration of that shortfall. This calculation precedes the separate possibility of admission. -/
namespace Talmud.SecurityForRansomAndBorrowedOx
open Catalog

def paragraph18 : List String := ["אי", "נמי", "כיון", "דהוא", "לא", "חטא", "וממוניה", "הוא", "דאזיק", "לא", "חמיר", "מילתא", "עילויה", "ובעי", "משכוניה"]
def paragraph19 : List String := ["א\"ל", "שבקן", "אסתגר", "בקמייתא:"]
def paragraph24 : List String := ["ונימא", "ליה", "תם", "שאילי", "מועד", "לא", "שאילי"]
def paragraph25 : List String := ["משום", "דא\"ל", "סוף", "סוף", "אי", "תם", "הוה", "פלגא", "נזקא", "בעית", "שלומי", "השתא", "נמי", "זיל", "שלים", "פלגא", "נזקא"]
def paragraph26 : List String := ["ונימא", "ליה", "אי", "תם", "הוה", "משתלם", "מגופו"]
def paragraph27 : List String := ["משום", "דא\"ל", "סוף", "סוף", "את", "לאו", "תורא", "בעית", "שלומי", "לדידי"]
def context40ap13 : List String := ["משבח", "ליה", "רבא", "לר\"נ", "בדרב", "אחא", "בר", "יעקב", "דאדם", "גדול", "הוא", "א\"ל", "לכשיבא", "לידך", "הביאהו", "לידי"]
def context40ap23 : List String := ["אמר", "רב", "הכא", "במאי", "עסקינן", "שהכיר", "בו", "שהוא", "נגחן"]
def context40ap16 : List String := ["אדיתיב", "וקא", "מעיין", "בה", "א\"ל", "תנן", "חייבי", "ערכין", "ממשכנין", "אותן", "חייבי", "חטאות", "ואשמות", "אין", "ממשכנין", "אותן", "חייבי", "כופרין", "מאי"]
def context40ap17 : List String := ["כיון", "דכפרה", "הוא", "כחטאת", "ואשם", "דמי", "מחמר", "חמיר", "עילויה", "ולא", "בעי", "משכוניה", "או", "דלמא", "כיון", "דלחבריה", "הוא", "דבעי", "מיתבא", "ליה", "ממונא", "הוא", "ולא", "לגבוה", "הוא", "ולא", "חמיר", "עליה", "ובעי", "משכוניה"]
def context40ap20 : List String := ["ת\"ר", "שאלו", "בחזקת", "תם", "ונמצא", "מועד", "בעלים", "משלמין", "חצי", "נזק", "ושואל", "משלם", "חצי", "נזק"]
def words : List String := paragraph18 ++ paragraph19 ++ paragraph24 ++ paragraph25 ++ paragraph26 ++ paragraph27

def proposedPledge (atonement personalAct : Bool) := !(atonement && personalAct)
def cost (half value : Nat) := min half value

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yaakov» then decide ((context40ap13.drop 4).take 4 = ["בדרב", "אחא", "בר", "יעקב"]) else
  if p = «rav-nachman-b-yaakov» then decide ((context40ap13.drop 3).take 1 = ["לר\"נ"]) else
  if p = «rav» then decide ((context40ap23.drop 0).take 2 = ["אמר", "רב"]) else
  false

theorem unsettled (atones : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (context40ap16.drop 16).take 3 = ["חייבי", "כופרין", "מאי"] ∧
     (context40ap17.drop 0).take 6 = ["כיון", "דכפרה", "הוא", "כחטאת", "ואשם", "דמי"] ∧
     (words.drop 2).take 7 = ["כיון", "דהוא", "לא", "חטא", "וממוניה", "הוא", "דאזיק"] ∧
     (words.drop 16).take 3 = ["שבקן", "אסתגר", "בקמייתא:"]) ∧
    (proposedPledge atones true ≠ proposedPledge atones false ↔ atones = true) := by
  refine ⟨by decide, ?_⟩
  cases atones <;> decide

theorem borrower (half value : Nat) :
    (inPassage «rav» = true ∧
     (context40ap20.drop 6).take 8 = ["בעלים", "משלמין", "חצי", "נזק", "ושואל", "משלם", "חצי", "נזק"] ∧
     (words.drop 21).take 5 = ["תם", "שאילי", "מועד", "לא", "שאילי"] ∧
     (words.drop 30).take 7 = ["אי", "תם", "הוה", "פלגא", "נזקא", "בעית", "שלומי"]) ∧
    (half ≤ value → cost half value = half ∧ cost half value + half = 2*half) := by
  refine ⟨by decide, ?_⟩
  unfold cost
  omega

theorem restoration (half value : Nat) :
    (inPassage «rav» = true ∧
     (words.drop 45).take 5 = ["אי", "תם", "הוה", "משתלם", "מגופו"] ∧
     (words.drop 52).take 8 = ["סוף", "סוף", "את", "לאו", "תורא", "בעית", "שלומי", "לדידי"]) ∧
    (value - (value - cost half value) = cost half value) := by
  refine ⟨by decide, ?_⟩
  unfold cost
  omega

end Talmud.SecurityForRansomAndBorrowedOx
