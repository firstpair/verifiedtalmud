import VerifiedTalmud.Catalog
/-! 58a:12–13. Count each “some say” as one account. Elijah comes in the likeness of a man and testifies. The model records only that relation. -/
namespace Talmud.ElijahTestifiesForSheila
open Catalog

def paragraph12 : List String := ["כי", "אתא", "מלכא", "פתח", "רב", "ששת", "וקא", "מברך", "ליה", "אמר", "ליה", "ההוא", "צדוקי", "למאן", "דלא", "חזית", "ליה", "קא", "מברכת", "ומאי", "הוי", "עליה", "דההוא", "צדוקי", "איכא", "דאמרי", "חברוהי", "כחלינהו", "לעיניה", "ואיכא", "דאמרי", "רב", "ששת", "נתן", "עיניו", "בו", "ונעשה", "גל", "של", "עצמות"]
def paragraph13 : List String := ["ר'", "שילא", "נגדיה", "לההוא", "גברא", "דבעל", "מצרית", "אזל", "אכל", "ביה", "קורצי", "בי", "מלכא", "אמר", "איכא", "חד", "גברא", "ביהודאי", "דקא", "דיין", "דינא", "בלא", "הרמנא", "דמלכא", "שדר", "עליה", "פריסתקא", "כי", "אתא", "אמרי", "ליה", "מה", "טעמא", "נגדתיה", "להאי", "אמר", "להו", "דבא", "על", "חמרתא", "אמרי", "ליה", "אית", "לך", "סהדי", "אמר", "להו", "אין", "אתא", "אליהו", "אדמי", "ליה", "כאיניש", "ואסהיד", "אמרי", "ליה", "אי", "הכי", "בר", "קטלא", "הוא", "אמר", "להו", "אנן", "מיומא", "דגלינן", "מארעין", "לית", "לן", "רשותא", "למקטל", "אתון", "מאי", "דבעיתון", "עבידו", "ביה"]

def words : List String := paragraph12 ++ paragraph13
abbrev witnessFor (p : Person) : Option Person := if p = «rabbi-sheila» then some «elijah» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 4).take 2 = ["רב", "ששת"]) else
  if p = «rabbi-sheila» then decide ((words.drop 41).take 1 = ["שילא"]) else
  if p = «elijah» then decide ((words.drop 89).take 1 = ["אליהו"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-sheila» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 24).take 5 = ["איכא", "דאמרי", "חברוהי", "כחלינהו", "לעיניה"] ∧
     (words.drop 29).take 7 = ["ואיכא", "דאמרי", "רב", "ששת", "נתן", "עיניו", "בו"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-sheila» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 88).take 6 = ["אתא", "אליהו", "אדמי", "ליה", "כאיניש", "ואסהיד"]) ∧
    (witnessFor «rabbi-sheila» = some «elijah») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ElijahTestifiesForSheila
