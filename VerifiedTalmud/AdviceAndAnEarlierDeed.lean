import VerifiedTalmud.Catalog
/-! 30b:2, 30b:9. Compare Rava’s oral advice case with signing as a witness. The Rabbis distinguish speech from a signature. Admon allows the easier-opponent explanation even for a signature. For a deed four years old, the first three uninterrupted years must be complete before the sale serves as protest. The six-year case on the next page falls one year short. -/
namespace Talmud.AdviceAndAnEarlierDeed
open Catalog

def paragraph2 : List String := ["ההוא", "דאמר", "ליה", "לחבריה", "מאי", "בעית", "בהאי", "ארעא", "אמר", "ליה", "מפלניא", "זבינא", "ואכלתיה", "שני", "חזקה", "אמר", "ליה", "פלניא", "גזלנא", "הוא"]
def paragraph9 : List String := ["וה\"מ", "דאכלה", "שבע", "דקדים", "חזקה", "דהאי", "לשטרא", "דהך"]
def context30bp3 : List String := ["אמר", "ליה", "והא", "אית", "לי", "סהדי", "דאתאי", "אימלכי", "בך", "ואמרת", "לי", "זיל", "זבין", "אמר", "ליה", "השני", "נוח", "לי", "הראשון", "קשה", "הימנו", "אמר", "רבא", "דינא", "קאמר", "ליה"]
def context30bp4 : List String := ["כמאן", "כאדמון", "דתנן", "העורר", "על", "השדה", "וחתום", "עליה", "בעד", "אדמון", "אומר", "השני", "נוח", "לי", "הראשון", "קשה", "הימנו", "וחכמים", "אומרים", "איבד", "את", "זכותו"]
def context30bp5 : List String := ["אפילו", "תימא", "רבנן", "התם", "עבד", "ליה", "מעשה", "אבל", "הכא", "דבורא", "עביד", "איניש", "דמיקרי", "ואמר"]
def context30bp7 : List String := ["ההוא", "דאמר", "ליה", "לחבריה", "מאי", "בעית", "בהאי", "ארעא", "אמר", "ליה", "מפלניא", "זבינא", "ואכלתיה", "שני", "חזקה", "אמר", "ליה", "והא", "נקיטנא", "שטרא", "דזבני", "ליה", "מיניה", "הא", "ארבעי", "שני"]
def context31ap1 : List String := ["אבל", "שית", "אין", "לך", "מחאה", "גדולה", "מזו:"]
def words : List String := paragraph2 ++ paragraph9

def lostClaim (signed adoptAdmon : Bool) := signed && !adoptAdmon
def precedingYears (total : Nat) := total - 4

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context30bp3.drop 21).take 2 = ["אמר", "רבא"]) else
  if p = «admon» then decide ((context30bp4.drop 9).take 2 = ["אדמון", "אומר"]) else
  false

theorem allegedRobber (opinion : Bool) :
    (inPassage «rava» = true ∧
     inPassage «admon» = true ∧
     (context30bp5.drop 7).take 3 = ["אבל", "הכא", "דבורא"] ∧
     (words.drop 10).take 5 = ["מפלניא", "זבינא", "ואכלתיה", "שני", "חזקה"] ∧
     (words.drop 17).take 3 = ["פלניא", "גזלנא", "הוא"]) ∧
    (lostClaim false opinion = false ∧ (lostClaim true opinion = false ↔ opinion = true)) := by
  refine ⟨by decide, ?_⟩
  cases opinion <;> decide

theorem fourYearDeed (total : Nat) :
    (inPassage «rava» = true ∧
     (context30bp7.drop 23).take 3 = ["הא", "ארבעי", "שני"] ∧
     (context31ap1.drop 0).take 7 = ["אבל", "שית", "אין", "לך", "מחאה", "גדולה", "מזו:"] ∧
     (words.drop 20).take 8 = ["וה\"מ", "דאכלה", "שבע", "דקדים", "חזקה", "דהאי", "לשטרא", "דהך"]) ∧
    ((3 ≤ precedingYears total ↔ 7 ≤ total) ∧ precedingYears 6 = 2) := by
  refine ⟨by decide, ?_⟩
  unfold precedingYears
  omega

end Talmud.AdviceAndAnEarlierDeed
