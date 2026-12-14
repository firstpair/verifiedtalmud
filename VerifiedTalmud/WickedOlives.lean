import VerifiedTalmud.Catalog
/-! 105a:13–14. A se’a is six kav, so two se’a are twelve kav. Take six kav to the se’a. -/
namespace Talmud.WickedOlives
open Catalog

def paragraph13 : List String := ["מאי", "פריצי", "זיתים", "אמר", "רב", "הונא", "רשעי", "זיתים", "אמר", "רב", "יוסף", "ומאי", "קראה", "(דניאל", "יא,", "יד)", "[ובני]", "פריצי", "עמך", "ינשאו", "להעמיד", "חזון", "ונכשלו", "ר\"נ", "בר", "יצחק", "אמר", "מהכא", "(יחזקאל", "יח,", "י)", "והוליד", "בן", "פריץ", "שופך", "דם"]
def paragraph14 : List String := ["וכמה", "פריצי", "זיתים", "ר'", "אלעזר", "אמר", "ארבעת", "קבין", "לקורה", "דבי", "ר'", "ינאי", "אמרי", "סאתים", "לקורה"]

def words : List String := paragraph13 ++ paragraph14


def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 5).take 1 = ["הונא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 10).take 1 = ["יוסף"]) else
  if p = «the-house-of-rebbi-yanna» then decide ((words.drop 47).take 1 = ["ינאי"]) else
  false

theorem textualCase (k s : Nat) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «the-house-of-rebbi-yanna» = true ∧
     (words.drop 42).take 3 = ["ארבעת", "קבין", "לקורה"]) ∧
    (k = 4 → s = 12 → s = k + 8) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (q : Nat) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «the-house-of-rebbi-yanna» = true ∧
     (words.drop 49).take 2 = ["סאתים", "לקורה"]) ∧
    (q = 6 → 2 * q = 12) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.WickedOlives
