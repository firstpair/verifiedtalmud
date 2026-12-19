import VerifiedTalmud.Catalog
/-! 62a:1, 62a:2–3, 62a:4, 62a:5–6. In the laborer and donkey examples a separate incidental use cannot by itself impose the wage restriction. Fix the purpose for which the hire was made. The first comparison questions any automatic effect on proceeds. For seventh-year produce, even transfer to a purchase price leaves ordinary labor wages outside the rule. Model the special penalty as an additional route affecting a transporter’s pay independently of treating his labor as a sale. Paying a debt and buying produce are distinct obstacles. Abaye goes on to propose a permitted form of transfer that must avoid the former. -/
namespace Talmud.WagesForHandlingWine
open Catalog

def paragraph1 : List String := ["מתני׳", "השוכר", "את", "הפועל", "לעשות", "עמו", "ביין", "נסך", "שכרו", "אסור", "שכרו", "לעשות", "עמו", "מלאכה", "אחרת", "אע\"פ", "שאמר", "לו", "העבר", "לי", "חבית", "של", "יין", "נסך", "ממקום", "למקום", "שכרו", "מותר", "השוכר", "את", "החמור", "להביא", "עליה", "יין", "נסך", "שכרה", "אסור", "שכרה", "לישב", "עליה", "אע\"פ", "שהניח", "עובד", "כוכבים", "לגינו", "עליה", "שכרה", "מותר:"]
def paragraph2 : List String := ["גמ׳", "מ\"ט", "שכרו", "אסור", "אילימא", "הואיל", "ויין", "נסך", "אסור", "בהנאה", "שכרו", "נמי", "אסור", "הרי", "ערלה", "וכלאי", "הכרם", "דאסורין", "בהנאה", "ותנן", "מכרן", "וקידש", "בדמיהן", "מקודשת"]
def paragraph3 : List String := ["אלא", "הואיל", "ותופס", "את", "דמיו", "כעבודת", "כוכבים", "והרי", "שביעית", "דתופס'", "את", "דמיה", "ותנן", "האומר", "לפועל", "הילך", "דינר", "זה", "לקוט", "לי", "בו", "ירק", "היום", "שכרו", "אסור", "לקוט", "לי", "ירק", "היום", "שכרו", "מותר"]
def paragraph4 : List String := ["א\"ר", "אבהו", "א\"ר", "יוחנן", "קנס", "הוא", "שקנסו", "חכמים", "בחמרין", "וביין", "נסך", "יין", "נסך", "הא", "דאמרן", "חמרין", "מאי", "היא", "דתניא", "החמרין", "שהיו", "עושין", "מלאכה", "בפירות", "שביעית", "שכרן", "שביעית"]
def paragraph5 : List String := ["מאי", "שכרן", "שביעית", "אילימא", "דיהבינן", "להו", "שכר", "מפירות", "שביעית", "נמצא", "זה", "פורע", "חובו", "מפירות", "שביעית", "והתורה", "אמרה", "(ויקרא", "כה,", "ו)", "לאכלה", "ולא", "לסחורה"]
def paragraph6 : List String := ["ואלא", "דקדוש", "שכרן", "בקדושת", "שביעית", "ומי", "קדוש", "והתניא", "האומר", "לפועל", "הילך", "דינר", "זה", "ולקוט", "לי", "ירק", "היום", "שכרו", "מותר", "לקוט", "לי", "ירק", "בו", "היום", "שכרו", "אסור"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
def context62ap4 : List String := ["א\"ר", "אבהו", "א\"ר", "יוחנן", "קנס", "הוא", "שקנסו", "חכמים", "בחמרין", "וביין", "נסך", "יין", "נסך", "הא", "דאמרן", "חמרין", "מאי", "היא", "דתניא", "החמרין", "שהיו", "עושין", "מלאכה", "בפירות", "שביעית", "שכרן", "שביעית"]
def context62ap7 : List String := ["אמר", "אביי", "לעולם", "יהבינן", "ליה", "שכר", "מפירות", "שביעית", "ודקא", "קשיא", "לך", "לאכלה", "ולא", "לסחורה", "דיהביה", "ניהליה", "בצד", "היתר", "כדתנן", "לא", "יאמר", "אדם", "לחבירו"]
def wageBan (main _incidental : Bool) := main
def wageSacred (purchase penalty : Bool) := purchase || penalty
def disallowed (debt ordinarySale : Bool) := debt || ordinarySale
def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((context62ap4.drop 0).take 2 = ["א\"ר", "אבהו"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context62ap4.drop 2).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «abaye» then decide ((context62ap7.drop 0).take 8 = ["אמר", "אביי", "לעולם", "יהבינן", "ליה", "שכר", "מפירות", "שביעית"]) else
  false

theorem incidental (purpose extra : Bool) :
    ((words.drop 18).take 6 = ["העבר", "לי", "חבית", "של", "יין", "נסך"] ∧
     (words.drop 44).take 4 = ["לגינו", "עליה", "שכרה", "מותר:"]) ∧
    (wageBan purpose extra = purpose) := by
  refine ⟨by decide, ?_⟩
  cases purpose <;> cases extra <;> decide

theorem produce  :
    ((words.drop 68).take 4 = ["מכרן", "וקידש", "בדמיהן", "מקודשת"] ∧
     (words.drop 97).take 6 = ["לקוט", "לי", "ירק", "היום", "שכרו", "מותר"]) ∧
    (wageSacred true false ≠ wageSacred false false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem specialPenalty  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 107).take 4 = ["קנס", "הוא", "שקנסו", "חכמים"]) ∧
    (wageSacred false true = true ∧ wageSacred false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem debt  :
    (inPassage «abaye» = true ∧
     (words.drop 150).take 3 = ["לאכלה", "ולא", "לסחורה"] ∧
     (words.drop 172).take 7 = ["לקוט", "לי", "ירק", "בו", "היום", "שכרו", "אסור"]) ∧
    (disallowed true false = true ∧ disallowed false true = true ∧ disallowed false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WagesForHandlingWine
