import VerifiedTalmud.Catalog
/-! 8b:1–3, 8b:6, 8b:8–10, 8b:13. A successful threat would affect the injured claimant too. In the orphans case assume no collection from them on the returned land. The existing lien on land sold during the father’s lifetime persists. Use Rav Huna’s example of maintenance in exchange for earnings. Treat taking the benefit and providing the reciprocal performance as one election. If the first purchaser has parted with both lower grades he cannot offer them in place of the last purchase. The reverse sale leaves both available, raising Abaye’s question about the new holder. Against Abaye’s proposal, Rava transfers the first purchaser’s rights. Assume the earlier waiver is available and test whether there is lower land to point to. -/
namespace Talmud.DefensesTransferredWithTheBestLand
open Catalog

def paragraph1 : List String := ["בנזקין", "נמי", "נימא", "הכי"]
def paragraph2 : List String := ["אלא", "הכא", "במאי", "עסקינן", "ביתמי", "דלאו", "בני", "פרעון", "נינהו", "ושיעבודא", "דיליה", "עליה", "דידיה", "רמיא"]
def paragraph3 : List String := ["הלכך", "ליכא", "למימר", "הכי"]
def paragraph6 : List String := ["מאי", "כגון", "זו"]
def paragraph8 : List String := ["פשיטא", "מכר", "לוקח", "בינונית", "וזיבורית", "ושייר", "עידית", "לפניו", "ליתו", "כולהו", "וליגבו", "מעידית"]
def paragraph9 : List String := ["דהא", "אחרונה", "היא", "ובינונית", "וזיבורית", "ליתנהו", "גביה", "דמצי", "למימר", "להו", "גבו", "מבינונית", "וזיבורית", "דלא", "ניחא", "לי", "בתקנתא", "דרבנן"]
def paragraph10 : List String := ["אבל", "מכר", "עידית", "ושייר", "בינונית", "וזיבורית", "מאי"]
def paragraph13 : List String := ["לוקח", "שני", "נמי", "מצי", "א\"ל", "גבי", "בינונית", "וזיבורית", "דכי", "זבין", "לוקח", "שני", "אדעתא", "דכל", "זכותא", "דה\"ל", "לראשון", "בגוה", "זבין"]
def context8ap20 : List String := ["משום", "דאמר", "להו", "אי", "שתקיתו", "ושקליתו", "כדינייכו", "שקליתו", "ואי", "לא", "מהדרנא", "שטרא", "דזיבורית", "למריה", "ושקליתו", "כולכו", "מזיבורית"]
def context8ap21 : List String := ["אי", "הכי"]
def context8bp5 : List String := ["כדרבא", "דאמר", "רבא", "כל", "האומר", "אי", "אפשי", "בתקנת", "חכמים", "כגון", "זו", "שומעין", "לו"]
def context8bp7 : List String := ["כדרב", "הונא", "דאמר", "רב", "הונא", "יכולה", "אשה", "שתאמר", "לבעלה", "איני", "ניזונית", "ואיני", "עושה:"]
def context8bp11 : List String := ["סבר", "אביי", "למימר", "אתו", "כולהו", "גבו", "מעידית"]
def context8bp12 : List String := ["א\"ל", "רבא", "מה", "מכר", "ראשון", "לשני", "כל", "זכות", "שתבא", "לידו", "וכיון", "דאילו", "אתו", "גבי", "לוקח", "ראשון", "מצי", "אגבי", "להו", "מבינונית", "וזיבורית", "ואע\"פ", "דכי", "זבני", "בינונית", "וזיבורית", "אכתי", "עידית", "בני", "חורין", "הואי", "ואין", "נפרעין", "מנכסים", "משועבדים", "כל", "זמן", "דאיכא", "בני", "חורין", "מצי", "א\"ל", "לא", "ניחא", "לי", "בהאי", "תקנה"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph6 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph13

def threat (canCollect returned : Bool) := canCollect && returned
def obligations (accept : Bool) := (accept, accept)
def redirect (lowerHeld canWaive : Bool) := lowerHeld && canWaive
def passedRight (first conveys : Bool) := first && conveys

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context8bp5.drop 1).take 2 = ["דאמר", "רבא"]) else
  if p = «rav-huna» then decide ((context8bp7.drop 2).take 3 = ["דאמר", "רב", "הונא"]) else
  if p = «abaye» then decide ((context8bp11.drop 0).take 3 = ["סבר", "אביי", "למימר"]) else
  false

theorem orphans (sent : Bool) :
    ((context8ap20.drop 10).take 4 = ["מהדרנא", "שטרא", "דזיבורית", "למריה"] ∧
     (context8ap21.drop 0).take 2 = ["אי", "הכי"] ∧
     (words.drop 0).take 4 = ["בנזקין", "נמי", "נימא", "הכי"] ∧
     (words.drop 8).take 5 = ["ביתמי", "דלאו", "בני", "פרעון", "נינהו"] ∧
     (words.drop 18).take 4 = ["הלכך", "ליכא", "למימר", "הכי"]) ∧
    (threat false sent = false ∧ threat true sent = sent) := by
  refine ⟨by decide, ?_⟩
  cases sent <;> decide

theorem optOut (chosen : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 22).take 3 = ["מאי", "כגון", "זו"]) ∧
    (obligations chosen = (chosen,chosen) ∧ obligations false ≠ (false,true)) := by
  refine ⟨by decide, ?_⟩
  cases chosen <;> decide

theorem remainingAssets (waiver : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 26).take 7 = ["מכר", "לוקח", "בינונית", "וזיבורית", "ושייר", "עידית", "לפניו"] ∧
     (words.drop 42).take 2 = ["ליתנהו", "גביה"] ∧
     (words.drop 55).take 7 = ["אבל", "מכר", "עידית", "ושייר", "בינונית", "וזיבורית", "מאי"]) ∧
    (redirect false waiver = false ∧ (redirect true waiver = true ↔ waiver = true)) := by
  refine ⟨by decide, ?_⟩
  cases waiver <;> decide

theorem newBuyer (available : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (context8bp12.drop 2).take 8 = ["מה", "מכר", "ראשון", "לשני", "כל", "זכות", "שתבא", "לידו"] ∧
     (words.drop 62).take 8 = ["לוקח", "שני", "נמי", "מצי", "א\"ל", "גבי", "בינונית", "וזיבורית"] ∧
     (words.drop 75).take 6 = ["דכל", "זכותא", "דה\"ל", "לראשון", "בגוה", "זבין"]) ∧
    (passedRight (redirect available true) true = available ∧ passedRight false true = false) := by
  refine ⟨by decide, ?_⟩
  cases available <;> decide

end Talmud.DefensesTransferredWithTheBestLand
