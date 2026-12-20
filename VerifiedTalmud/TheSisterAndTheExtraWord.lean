import VerifiedTalmud.Catalog
/-! 20a:11, 20a:20. In the two proposed cases a remaining Torah bond with the first woman creates the sister obstacle. The stricter forbidden relation removes that bond. Hold independent impediments absent. In Rav Giddel’s report from Rav take the ordinary coupling of marriage and release as the baseline. The suggested extension applies where betrothal takes effect, separating a negative prohibition from one carrying karet. -/
namespace Talmud.TheSisterAndTheExtraWord
open Catalog

def paragraph11 : List String := ["אחותה", "שהיא", "יבמתה:", "אחותה", "דמאן", "אילימא", "דאיסור", "מצוה", "כיון", "דמדאורייתא", "רמיא", "קמיה", "פגע", "באחות", "זקוקתו", "אלא", "אחותה", "דאיסור", "ערוה:"]
def paragraph20 : List String := ["א\"ה", "חייבי", "לאוין", "נמי", "הא", "רבי", "רחמנא", "יבמתו", "ומה", "ראית"]
def context20ap18 : List String := ["אמר", "רב", "גידל", "אמר", "רב", "אמר", "קרא", "(דברים", "כה,", "ז)", "ועלתה", "יבמתו", "השערה", "שאין", "ת\"ל", "יבמתו", "מה", "תלמוד", "לומר", "יבמתו", "יש", "לך", "יבמה", "אחת", "שעולה", "לחליצה", "ואינה", "עולה", "לייבום", "ואיזו", "זו", "חייבי", "לאוין"]
def context20ap19 : List String := ["ואימא", "חייבי", "כריתות", "אמר", "קרא", "(דברים", "כה,", "ז)", "אם", "לא", "יחפוץ", "האיש", "לקחת", "הא", "חפץ", "מייבם", "כל", "העולה", "לייבום", "עולה", "לחליצה", "וכל", "שאין", "עולה", "לייבום", "אינו", "עולה", "לחליצה"]
def context20bp1 : List String := ["מסתברא", "חייבי", "לאוין", "תפסי", "בהו", "קדושין", "חייבי", "כריתות", "לא", "תפסי", "בהו", "קדושין"]
def words : List String := paragraph11 ++ paragraph20

def releaseNeeded (canMarry betrothal : Bool) := canMarry || betrothal

def inPassage (p : Person) : Bool :=
  if p = «rav-giddel» then decide ((context20ap18.drop 1).take 2 = ["רב", "גידל"]) else
  if p = «rav» then decide ((context20ap18.drop 3).take 4 = ["אמר", "רב", "אמר", "קרא"]) else
  false

theorem whichSister (strict ownBond : Bool) :
    ((words.drop 3).take 2 = ["אחותה", "דמאן"] ∧
     (words.drop 15).take 4 = ["אלא", "אחותה", "דאיסור", "ערוה:"]) ∧
    (releaseNeeded false (!strict) = false ∧ ownBond = true ↔ strict = true ∧ ownBond = true) := by
  refine ⟨by decide, ?_⟩
  cases strict <;> cases ownBond <;> decide

theorem whichException (m b : Bool) :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     (context20ap19.drop 16).take 5 = ["כל", "העולה", "לייבום", "עולה", "לחליצה"] ∧
     (context20bp1.drop 1).take 5 = ["חייבי", "לאוין", "תפסי", "בהו", "קדושין"] ∧
     (context20bp1.drop 6).take 6 = ["חייבי", "כריתות", "לא", "תפסי", "בהו", "קדושין"] ∧
     (words.drop 23).take 6 = ["הא", "רבי", "רחמנא", "יבמתו", "ומה", "ראית"]) ∧
    (releaseNeeded m b ≠ m ↔ m = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases b <;> decide

end Talmud.TheSisterAndTheExtraWord
