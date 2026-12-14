import VerifiedTalmud.Catalog
/-! 29b:14–15. Vinegar is not poured as a libation, and with one seal in place he will not trouble to forge it. With neither risk no second seal is needed. Cooked wine is likewise not poured as a libation, so only the risk of exchange would call for a second seal. Rabbi Ile’a, who cites the rule, is left unnamed. -/
namespace Talmud.SingleSealForVinegar
open Catalog

def paragraph14 : List String := ["והחומץ", "של", "עובדי", "כוכבים", "שהיה", "מתחלתו", "יין:", "פשיטא", "משום", "דאחמיץ", "פקע", "ליה", "איסוריה", "אמר", "רב", "אשי", "הא", "אתא", "לאשמועינן", "חומץ", "שלנו", "ביד", "עובד", "כוכבים", "אין", "צריך", "חותם", "בתוך", "חותם", "אי", "משום", "אינסוכי", "לא", "מנסכי", "ואי", "משום", "איחלופי", "כיון", "דאיכא", "חותם", "לא", "טרח", "ומזייף"]
def paragraph15 : List String := ["אמר", "רבי", "אילעא", "שנינו", "יין", "מבושל", "של", "עובדי", "כוכבים", "שהיה", "מתחלתו", "יין", "אסור", "פשיטא", "משום", "דאיבשיל", "פקע", "ליה", "איסורא", "אמר", "רב", "אשי", "הא", "אתא", "לאשמועינן", "יין", "מבושל", "שלנו", "ביד", "עובדי", "כוכבים", "אין", "צריך", "חותם", "בתוך", "חותם", "אי", "משום", "אינסוכי", "לא", "מנסכי", "ואי", "משום"]

def words : List String := paragraph14 ++ paragraph15
abbrev needsDoubleSeal (libationRisk exchangeRisk : Bool) := libationRisk || exchangeRisk

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 13).take 5 = ["אמר", "רב", "אשי", "הא", "אתא"]) else
  false

theorem textualCase (l e : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 19).take 10 = ["חומץ", "שלנו", "ביד", "עובד", "כוכבים", "אין", "צריך", "חותם", "בתוך", "חותם"]) ∧
    (needsDoubleSeal l e = false ↔ l = false ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 68).take 11 = ["יין", "מבושל", "שלנו", "ביד", "עובדי", "כוכבים", "אין", "צריך", "חותם", "בתוך", "חותם"]) ∧
    (needsDoubleSeal false e = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.SingleSealForVinegar
