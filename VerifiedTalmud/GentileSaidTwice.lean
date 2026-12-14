import VerifiedTalmud.Catalog
/-! 75a:1–3. The first flag marks a single Jew living with a gentile. The reason given for Rav applies the same way in both places. Rav Yosef now understands one mention for the alley and one for the courtyard. -/
namespace Talmud.GentileSaidTwice
open Catalog

def paragraph1 : List String := ["הוה", "אמינא", "דירת", "עובד", "כוכבים", "שמה", "דירה", "קא", "משמע", "לן", "דדירת", "עובד", "כוכבים", "לא", "שמה", "דירה", "ואי", "מהכא", "הוה", "אמינא", "לא", "ידענא", "בתים", "כמה", "קא", "משמע", "לן", "בתים", "תרין"]
def paragraph2 : List String := ["השתא", "דאמר", "רב", "אפילו", "חצר", "טעמא", "דרב", "דקא", "סבר", "אסור", "לעשות", "יחיד", "במקום", "עובד", "כוכבים"]
def paragraph3 : List String := ["אמר", "רב", "יוסף", "אי", "הכי", "היינו", "דשמענא", "ליה", "לרבי", "טבלא", "דאמר", "עובד", "כוכבים", "עובד", "כוכבים", "תרי", "זימני", "ולא", "ידענא", "מאי", "אמר:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev eruvBarred (aloneWithGentile isCourtyard : Bool) := aloneWithGentile

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 30).take 3 = ["דאמר", "רב", "אפילו"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 45).take 2 = ["רב", "יוסף"]) else
  if p = «rabbi-tavla» then decide ((words.drop 52).take 2 = ["לרבי", "טבלא"]) else
  false

theorem textualCase (a c : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-tavla» = true ∧
     (words.drop 38).take 6 = ["אסור", "לעשות", "יחיד", "במקום", "עובד", "כוכבים"]) ∧
    (eruvBarred true c = true ∧ eruvBarred a true = eruvBarred a false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases c <;> decide

theorem consequence (alley courtyard : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-tavla» = true ∧
     (words.drop 55).take 6 = ["עובד", "כוכבים", "עובד", "כוכבים", "תרי", "זימני"]) ∧
    (alley = 1 → courtyard = 1 → alley + courtyard = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.GentileSaidTwice
