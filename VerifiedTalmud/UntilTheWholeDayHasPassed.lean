import VerifiedTalmud.Catalog
/-! 41a:7. In the rebuilding explanation of Rabban Yoḥanan ben Zakkai’s ordinance allow the actual time to be later than the usual one. The two decisions differ exactly in the intervening interval. Rav Naḥman bar Yitzḥak attributes the rule to Rabbi Yehuda’s reading. Compare the full-day prohibition with release at an earlier point. Two accounts that choose the full day are indistinguishable by their earliest permission alone. -/
namespace Talmud.UntilTheWholeDayHasPassed
open Catalog

def words : List String := ["ושיהא", "יום", "הנף", "כולו", "אסור:"]
def context41ap6 : List String := ["מתני׳", "בראשונה", "היה", "לולב", "ניטל", "במקדש", "שבעה", "ובמדינה", "יום", "אחד", "משחרב", "בית", "המקדש", "התקין", "רבן", "יוחנן", "בן", "זכאי", "שיהא", "לולב", "ניטל", "במדינה", "שבעה", "זכר", "למקדש"]
def context41ap11 : List String := ["לא", "צריכא", "דאיבני", "בליליא", "אי", "נמי", "סמוך", "לשקיעת", "החמה", "(אמר)", "רב", "נחמן", "בר", "יצחק", "אמר", "רבן", "יוחנן", "בן", "זכאי", "בשיטת", "ר'", "יהודה", "אמר'", "דאמר", "מן", "התורה", "הוא", "אסור", "דכתיב"]
def context41ap9 : List String := ["ושיהא", "יום", "הנף:", "מ\"ט", "מהרה", "יבנה", "בית", "המקדש", "ויאמרו", "אשתקד", "מי", "לא", "אכלנו", "בהאיר", "מזרח", "השתא", "נמי", "ניכול", "ואינהו", "לא", "ידעי", "דאשתקד", "דלא", "הוה", "בית", "המקדש", "האיר", "מזרח", "התיר", "השתא", "דאיכא", "בית", "המקדש", "עומר", "מתיר"]
def context41ap10 : List String := ["דאיבני", "אימת", "אילימא", "דאיבני", "בשיתסר", "הרי", "התיר", "האיר", "מזרח", "אלא", "דאיבני", "בחמיסר", "מחצות", "היום", "ולהלן", "תשתרי", "דהא", "תנן", "הרחוקים", "מותרין", "מחצות", "היום", "ולהלן", "לפי", "שאין", "ב\"ד", "מתעצלים", "בו"]


def allowed (limit now : Nat) := decide (limit ≤ now)

def inPassage (p : Person) : Bool :=
  if p = «rabban-yochanan-b-zakkai» then decide ((context41ap6.drop 14).take 4 = ["רבן", "יוחנן", "בן", "זכאי"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((context41ap11.drop 10).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context41ap11.drop 19).take 3 = ["בשיטת", "ר'", "יהודה"]) else
  false

theorem unexpectedDelay (noon actual now : Nat) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     (context41ap9.drop 29).take 6 = ["השתא", "דאיכא", "בית", "המקדש", "עומר", "מתיר"] ∧
     (context41ap10.drop 18).take 5 = ["הרחוקים", "מותרין", "מחצות", "היום", "ולהלן"] ∧
     (context41ap11.drop 2).take 7 = ["דאיבני", "בליליא", "אי", "נמי", "סמוך", "לשקיעת", "החמה"] ∧
     (words.drop 0).take 5 = ["ושיהא", "יום", "הנף", "כולו", "אסור:"]) ∧
    (noon ≤ actual → (allowed noon now = true ∧ allowed actual now = false ↔ noon ≤ now ∧ now < actual)) := by
  refine ⟨by decide, ?_⟩
  simp [allowed] <;> omega

theorem differentBasis (a b : Nat) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 1).take 4 = ["יום", "הנף", "כולו", "אסור:"]) ∧
    ((∀ n, allowed a n = allowed b n) ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h
    have ha := h a
    have hb := h b
    simp [allowed] at ha hb
    omega
  · intro h n
    rw [h]

end Talmud.UntilTheWholeDayHasPassed
