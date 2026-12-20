import VerifiedTalmud.Catalog
/-! 8b:3. The earlier report comes through Rav Yehuda from Rav, with an alternative attribution to Rabbi Yehoshua ben Ḥananya, who gives the same seven-year answer to the emperor. In the text’s arithmetic, twelve months multiplied by seven yield seven years and five multiplied by three yield fifteen months. These figures are premises of the exposition. Read the curse argument as preferring the longer of the two stated alternatives once their order has been fixed by the preceding verse. Show which maximum is selected for any pair in this order. -/
namespace Talmud.ComparingTheProposedIntervals
open Catalog

def words : List String := ["איבעית", "אימא", "מכל", "הבהמה", "כתיב", "אי", "בעית", "אימא", "קללה", "הוא", "קללה", "שדי", "עילויה"]
def context8bp4 : List String := ["א\"ל", "קיסר", "לרבי", "יהושע", "בן", "חנניה", "נחש", "לכמה", "מיעבר", "ומוליד", "א\"ל", "לשב", "שני", "והא", "סבי", "דבי", "אתונא", "ארבעינהו", "ואוליד", "לתלת", "הנהו", "מיעברי", "הוו", "מעיקרא", "ד'", "[שנין]", "והא", "קמשמשי", "שמושי", "אינהו", "נמי", "משמשי", "כאדם"]
def context8ap15 : List String := ["מנא", "הני", "מילי", "אמר", "רב", "יהודה", "אמר", "רב", "ומטו", "בה", "משום", "דר'", "יהושע", "בן", "חנניא", "שנאמר", "(בראשית", "ג,", "יד)", "ארור", "אתה", "מכל", "הבהמה", "ומכל", "חית", "השדה", "אם", "מבהמה", "נתקללה", "מחיה", "לא", "כ\"ש"]
def context8ap16 : List String := ["אלא", "לומר", "לך", "כשם", "שנתקללה", "הבהמה", "מחיה", "אחד", "לשבעה", "ומאי", "ניהו", "חמור", "מחתול", "כך", "נתקלל", "הוא", "מבהמה", "אחת", "לשבע", "דהוה", "ליה", "שב", "שני"]
def context8bp2 : List String := ["ואימא", "כשם", "שנתקללה", "בהמה", "מחיה", "אחד", "לשלש", "ומאי", "ניהו", "עז", "מחתול", "כך", "נתקלל", "הוא", "מבהמה", "אחד", "לשלש", "דהוה", "ליה", "חמיסר", "ירחי"]
def context8bp1 : List String := ["מי", "כתיב", "מכל", "החיה", "ומכל", "הבהמה", "מכל", "הבהמה", "ומכל", "החיה", "כתיב", "ארור", "הוא", "מבהמה", "שנתקללה", "מחיה"]


def projected (base ratio : Nat) := base * ratio

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((context8bp4.drop 2).take 4 = ["לרבי", "יהושע", "בן", "חנניה"]) else
  false

theorem reading :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (context8ap16.drop 11).take 2 = ["חמור", "מחתול"] ∧
     (context8bp2.drop 9).take 2 = ["עז", "מחתול"] ∧
     (context8bp1.drop 6).take 5 = ["מכל", "הבהמה", "ומכל", "החיה", "כתיב"] ∧
     (context8ap15.drop 3).take 12 = ["אמר", "רב", "יהודה", "אמר", "רב", "ומטו", "בה", "משום", "דר'", "יהושע", "בן", "חנניא"] ∧
     (context8bp4.drop 11).take 2 = ["לשב", "שני"] ∧
     (words.drop 0).take 5 = ["איבעית", "אימא", "מכל", "הבהמה", "כתיב"]) ∧
    (projected 12 7 = 7 * 12 ∧ projected 5 3 = 15 ∧ projected 12 7 - projected 5 3 = 69) := by
  refine ⟨by decide, ?_⟩
  decide

theorem larger (smaller largerDays : Nat) :
    ((context8ap16.drop 11).take 2 = ["חמור", "מחתול"] ∧
     (context8bp2.drop 9).take 2 = ["עז", "מחתול"] ∧
     (words.drop 5).take 8 = ["אי", "בעית", "אימא", "קללה", "הוא", "קללה", "שדי", "עילויה"]) ∧
    (smaller < largerDays → max smaller largerDays = largerDays ∧ smaller ≠ max smaller largerDays) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ComparingTheProposedIntervals
