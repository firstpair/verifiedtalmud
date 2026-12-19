import VerifiedTalmud.Catalog
/-! 15b:10–11. In Abaye’s challenge to Rabba, consider just the two explanations for the baraita’s restrictions. Within this argument either ground suffices, so the restriction alone does not pick one. The argument treats permission to be alone as inconsistent with the suggested direct suspicion. On its own premises the remaining explanation is possible resale. This describes the text’s reasoning about the cited cases. -/
namespace Talmud.AbayesResaleObjection
open Catalog

def paragraph10 : List String := ["ועוד", "תניא", "אין", "מוכרין", "להם", "לא", "זיין", "ולא", "כלי", "זיין", "ואין", "משחיזין", "להן", "את", "הזיין", "ואין", "מוכרין", "להן", "לא", "סדן", "ולא", "קולרין", "ולא", "כבלים", "ולא", "שלשלאות", "של", "ברזל", "אחד", "עובד", "כוכבים", "ואחד", "כותי"]
def paragraph11 : List String := ["מ\"ט", "אי", "נימא", "דחשידי", "אשפיכות", "דמים", "ומי", "חשידי", "האמרת", "ומייחדין", "עמהן", "אלא", "משום", "דאתי", "לזבונה", "לעובד", "כוכבים"]

def words : List String := paragraph10 ++ paragraph11
def context15bp6 : List String := ["רבה", "זבין", "ההוא", "חמרא", "לישראל", "החשיד", "למכור", "לעובד", "כוכבים", "א\"ל", "אביי", "מ\"ט", "עבד", "מר", "הכי", "א\"ל", "אנא", "לישראל", "זביני", "א\"ל", "והא", "אזיל", "ומזבין", "ליה", "לעובד", "כוכבים", "לעובד", "כוכבים", "קא", "מזבין", "לישראל", "לא", "קא", "מזבין"]
def context15bp9 : List String := ["ומוסרין", "בהמה", "לרועה", "שלהן", "ומייחדין", "עמהם", "ומוסרין", "להם", "תינוק", "ללמדו", "ספר", "וללמדו", "אומנות", "אלמא", "לא", "חשידי"]
def restricts (suspected resale : Bool) := suspected || resale
def consistent (suspected resale : Bool) := !suspected && restricts suspected resale
def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context15bp6.drop 10).take 1 = ["אביי"]) else
  if p = «rabbah-b-nachmani» then decide ((context15bp6.drop 0).take 2 = ["רבה", "זבין"]) else
  false

theorem textualCase (indirect : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 2).take 8 = ["אין", "מוכרין", "להם", "לא", "זיין", "ולא", "כלי", "זיין"] ∧
     (words.drop 10).take 5 = ["ואין", "משחיזין", "להן", "את", "הזיין"] ∧
     (words.drop 18).take 10 = ["לא", "סדן", "ולא", "קולרין", "ולא", "כבלים", "ולא", "שלשלאות", "של", "ברזל"] ∧
     (words.drop 28).take 5 = ["אחד", "עובד", "כוכבים", "ואחד", "כותי"]) ∧
    (((context15bp9.drop 4).take 2 = ["ומייחדין", "עמהם"]) ∧ (restricts true indirect = restricts indirect true ∧ restricts false false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases indirect <;> decide

theorem consequence (direct resale : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 34).take 5 = ["אי", "נימא", "דחשידי", "אשפיכות", "דמים"] ∧
     (words.drop 41).take 3 = ["האמרת", "ומייחדין", "עמהן"] ∧
     (words.drop 44).take 6 = ["אלא", "משום", "דאתי", "לזבונה", "לעובד", "כוכבים"]) ∧
    (((context15bp9.drop 4).take 2 = ["ומייחדין", "עמהם"]) ∧ (consistent direct resale = true ↔ direct = false ∧ resale = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases direct <;> cases resale <;> decide

end Talmud.AbayesResaleObjection
