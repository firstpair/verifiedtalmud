import VerifiedTalmud.Catalog
/-! 99b:9–11. The mishna gives four cubits for a private path and sixteen for a public road. The first flag selects Rav Zevid’s report, a decree in every case; in Rav Mesharshiya’s report the mishna speaks only of a crooked replacement, recorded by the second flag. -/
namespace Talmud.PublicRoadAndCrookedPath
open Catalog

def paragraph9 : List String := ["דרך", "היחיד", "ד'", "אמות", "דרך", "הרבים", "שש", "עשרה", "אמה", "דרך", "המלך", "אין", "לה", "שיעור", "דרך", "הקבר", "אין", "לה", "שיעור", "המעמד", "דייני", "צפורי", "אמרו", "בית", "ארבעה", "קבין:"]
def paragraph10 : List String := ["גמ׳", "אמאי", "שלו", "לא", "הגיעו", "לינקוט", "פזרא", "וליתיב", "שמעת", "מינה", "לא", "עביד", "איניש", "דינא", "לנפשיה", "אפי'", "במקום", "פסידא"]
def paragraph11 : List String := ["אמר", "רב", "זביד", "משמיה", "דרבא", "גזירה", "שמא", "יתן", "להן", "דרך", "עקלתון", "רב", "משרשיא", "משמיה", "דרבא", "אמר", "בנותן", "להם", "דרך", "עקלתון"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev forfeits (zevidReport crooked : Bool) := zevidReport || crooked

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((words.drop 44).take 5 = ["אמר", "רב", "זביד", "משמיה", "דרבא"]) else
  if p = «rav-mesharshiya» then decide ((words.drop 55).take 4 = ["רב", "משרשיא", "משמיה", "דרבא"]) else
  if p = «rava» then decide ((words.drop 47).take 3 = ["משמיה", "דרבא", "גזירה"]) else
  false

theorem textualCase (priv pub : Nat) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rav-mesharshiya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 4).take 5 = ["דרך", "הרבים", "שש", "עשרה", "אמה"]) ∧
    (priv = 4 → pub = 16 → pub = 4 * priv) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (c : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rav-mesharshiya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 60).take 4 = ["בנותן", "להם", "דרך", "עקלתון"]) ∧
    (forfeits false c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.PublicRoadAndCrookedPath
