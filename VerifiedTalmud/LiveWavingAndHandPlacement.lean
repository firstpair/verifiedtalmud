import VerifiedTalmud.Catalog
/-! 62b:6, 62b:7. Within peace offerings the restrictive word limits live waving to communal offerings. An individual peace offering has hand placement despite lacking live waving. Ravina reserves communal hand placement for the two traditional exceptions. For a communal offering that is not one of those, even live waving does not imply hand placement. -/
namespace Talmud.LiveWavingAndHandPlacement
open Catalog

def paragraph6 : List String := ["מיעט", "רחמנא", "גבי", "זבחי", "שלמי", "צבור", "אותם", "אותם", "למעוטי", "זבחי", "שלמי", "יחיד"]
def paragraph7 : List String := ["ויהיו", "זבחי", "שלמי", "צבור", "טעונין", "סמיכה", "מקל", "וחומר", "ומה", "זבחי", "שלמי", "יחיד", "שאין", "טעונין", "תנופה", "חיים", "טעונין", "סמיכה", "זבחי", "שלמי", "צבור", "שטעונין", "תנופה", "חיים", "אינו", "דין", "שטעונין", "סמיכה", "אמר", "רבינא", "גמירי", "שתי", "סמיכות", "בצבור"]

def words : List String := paragraph6 ++ paragraph7
def context62bp7 : List String := ["ויהיו", "זבחי", "שלמי", "צבור", "טעונין", "סמיכה", "מקל", "וחומר", "ומה", "זבחי", "שלמי", "יחיד", "שאין", "טעונין", "תנופה", "חיים", "טעונין", "סמיכה", "זבחי", "שלמי", "צבור", "שטעונין", "תנופה", "חיים", "אינו", "דין", "שטעונין", "סמיכה", "אמר", "רבינא", "גמירי", "שתי", "סמיכות", "בצבור"]
def liveWave (communal : Bool) := communal
def hands (communal reserved : Bool) := !communal || reserved
def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((context62bp7.drop 28).take 2 = ["אמר", "רבינא"]) else
  false

theorem individual  :
    ((words.drop 7).take 5 = ["אותם", "למעוטי", "זבחי", "שלמי", "יחיד"]) ∧
    (liveWave false = false ∧ hands false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem communal (exception : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 42).take 4 = ["גמירי", "שתי", "סמיכות", "בצבור"]) ∧
    (hands true exception = true ↔ exception = true ∧ liveWave true = true) := by
  refine ⟨by decide, ?_⟩
  cases exception <;> decide

end Talmud.LiveWavingAndHandPlacement
