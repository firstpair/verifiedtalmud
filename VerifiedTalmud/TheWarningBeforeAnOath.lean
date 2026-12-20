import VerifiedTalmud.Catalog
/-! 25a:3. Consider two proposed reasons for insisting on the court’s understanding. In the absence of the alternative, the warning identifies the risk of private renaming raised with Rav Ashi. Money concealed in a cane can be placed in the lender’s hands temporarily while everyone uses the same words for money. This other reason for the warning blocks the inference from its existence. -/
namespace Talmud.TheWarningBeforeAnOath
open Catalog

def words : List String := ["ומדקאמר", "על", "דעתינו", "מכלל", "דעביד", "אינש", "דמשתבע", "אדעתא", "דנפשיה"]
def context24bp7 : List String := ["אמר", "ליה", "רבינא", "לרב", "אשי", "ודילמא", "האי", "גברא", "קינא", "דשומשמני", "חזא", "ואסיק", "להון", "שמא", "עולי", "מצרים", "ושפיר", "משתבע"]
def context25ap2 : List String := ["ועל", "דעתא", "דנפשיה", "לא", "עביד", "איניש", "דמשתבע", "והתניא", "כשהן", "משביעין", "אותו", "אומרים", "לו", "הוי", "יודע", "שלא", "על", "תנאי", "שבלבך", "אנו", "משביעין", "אותך", "אלא", "על", "דעתינו", "ועל", "דעת", "בית", "דין", "לאפוקי", "מאי", "לאו", "לאפוקי", "דאסיק", "להו", "לאיסקונדרי", "ואסיק", "להון", "שמא", "זוזי"]
def context25ap4 : List String := ["לא", "לאפוקי", "מקניא", "דרבא", "דההוא", "גברא", "דהוה", "מסיק", "בחבריה", "זוזי", "אתא", "לקמיה", "דרבא", "אמר", "ליה", "ללווה", "זיל", "פרע", "לי", "אמר", "ליה", "פרעתיך", "אמר", "ליה", "רבא", "אם", "כן", "זיל", "אישתבע", "ליה", "דפרעתיה"]
def context25ap5 : List String := ["אזל", "ואייתי", "קניא", "ויהיב", "זוזי", "בגויה", "והוה", "מסתמיך", "ואזיל", "ואתי", "עליה", "לבי", "דינא", "אמר", "ליה", "למלוה", "נקוט", "האי", "קניא", "בידך", "נסב", "ספר", "תורה", "ואישתבע", "דפרעיה", "כל", "מה", "דהוה", "ליה", "בידיה"]
def context25ap6 : List String := ["ההוא", "מלוה", "רגז", "ותברה", "לההוא", "קניא", "ואישתפך", "הנהו", "זוזי", "לארעא", "ואישתכח", "דקושטא", "אישתבע"]


def needsWarning (privateSense shamTransfer : Bool) := privateSense || shamTransfer

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((context24bp7.drop 2).take 1 = ["רבינא"]) else
  if p = «rav-ashi» then decide ((context24bp7.drop 3).take 2 = ["לרב", "אשי"]) else
  if p = «rava» then decide ((context25ap4.drop 2).take 2 = ["מקניא", "דרבא"]) else
  false

theorem inference (n t : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (context25ap2.drop 22).take 7 = ["אלא", "על", "דעתינו", "ועל", "דעת", "בית", "דין"] ∧
     (words.drop 0).take 3 = ["ומדקאמר", "על", "דעתינו"]) ∧
    (needsWarning n t = true → (n = false → t = true)) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases t <;> decide

theorem cane :
    (inPassage «rava» = true ∧
     (context25ap2.drop 22).take 7 = ["אלא", "על", "דעתינו", "ועל", "דעת", "בית", "דין"] ∧
     (context25ap5.drop 16).take 4 = ["נקוט", "האי", "קניא", "בידך"] ∧
     (context25ap6.drop 6).take 4 = ["ואישתפך", "הנהו", "זוזי", "לארעא"] ∧
     (words.drop 3).take 6 = ["מכלל", "דעביד", "אינש", "דמשתבע", "אדעתא", "דנפשיה"]) ∧
    (needsWarning false true = needsWarning true false ∧ needsWarning false false ≠ needsWarning false true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheWarningBeforeAnOath
