import VerifiedTalmud.Catalog
/-! 31a:1–3. First flag: the wine is a Jew’s wine deposited with a gentile; second: it is the gentile’s own nondescript wine. Deposited wine may not be drunk but may be used for benefit; the gentile’s nondescript wine is forbidden even for benefit. First flag: the gentile designated a corner for the wine; second: the lenient teaching. Rabbi Tanḥum of Parod has no catalog entry and is left unnamed. The designated corner is the case the Gemara gives for produce (31a:2). -/
namespace Talmud.WineDepositedWithAGentile
open Catalog

def paragraph1 : List String := ["סתם", "יינם", "אסור", "בהנאה", "ומטמא", "טומאת", "משקין", "ברביעית", "המפקיד", "יינו", "אצל", "עובד", "כוכבים", "אסור", "בשתיה", "ומותר", "בהנאה"]
def paragraph2 : List String := ["והתנן", "המפקיד", "פירותיו", "אצל", "עובד", "כוכבים", "הרי", "הן", "כפירותיו", "של", "עובד", "כוכבים", "לשביעית", "ולמעשר", "כגון", "שייחד", "לו", "קרן", "זוית"]
def paragraph3 : List String := ["אי", "הכי", "בשתיה", "נמי", "לישתרי", "דהא", "רבי", "יוחנן", "אקלע", "לפרוד", "אמר", "כלום", "יש", "משנת", "בר", "קפרא", "תנא", "ליה", "ר'", "תנחום", "דמן", "פרוד", "המפקיד", "יינו", "אצל", "עובד", "כוכבים", "מותר", "בשתיה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev benefitAllowed (deposited nondescript : Bool) : Bool := deposited && !nondescript
abbrev drinkAllowed (designatedCorner lenientView : Bool) : Bool := designatedCorner && lenientView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 43).take 1 = ["יוחנן"]) else
  if p = «bar-kappara» then decide ((words.drop 51).take 1 = ["קפרא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 13).take 4 = ["אסור", "בשתיה", "ומותר", "בהנאה"]) ∧
    (benefitAllowed true false = true ∧ benefitAllowed false true = false ∧ benefitAllowed false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 58).take 7 = ["המפקיד", "יינו", "אצל", "עובד", "כוכבים", "מותר", "בשתיה"]) ∧
    (drinkAllowed true true = true ∧ drinkAllowed false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.WineDepositedWithAGentile
