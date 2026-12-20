import VerifiedTalmud.Catalog
/-! 3a:18. The discussion tries to locate Rav Pappa’s distinction in pits. For the nine- and ten-handbreadth examples use the later inferred threshold for death. Neither numeral appears explicitly. On the reply the smaller example is primary for injuries and the larger primary for death. Choose one of these two roles for the comparison without excluding injuries in deeper pits. -/
namespace Talmud.PitDepthAndTwoPrimaryCases
open Catalog

def words : List String := ["תולדה", "דבור", "מאי", "ניהו", "אילימא", "אב", "י'", "ותולדה", "ט'", "לא", "ט'", "כתיבי", "ולא", "י'", "כתיבי"]
def context3ap17 : List String := ["מאי", "שנא", "רגל", "דהזיקו", "מצוי", "וממונך", "ושמירתו", "עליך", "הני", "נמי", "הזיקן", "מצוי", "וממונך", "ושמירתן", "עליך", "אלא", "תולדה", "דרגל", "כרגל", "וכי", "קאמר", "רב", "פפא", "אתולדה", "דבור"]
def context3ap19 : List String := ["הא", "לא", "קשיא", "(שמות", "כא,", "לד)", "והמת", "יהיה", "לו", "אמר", "רחמנא", "וקים", "להו", "לרבנן", "י'", "עבדן", "מיתה", "ט'", "נזיקין", "עבדי", "מיתה", "לא", "עבדי"]
def context3ap20 : List String := ["סוף", "סוף", "זה", "אב", "למיתה", "וזה", "אב", "לנזקין"]


def fatalDepth (hands : Nat) := 10 ≤ hands
def nearPair (hands : Nat) := hands = 9 ∨ hands = 10

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context3ap17.drop 19).take 6 = ["וכי", "קאמר", "רב", "פפא", "אתולדה", "דבור"]) else
  false

theorem suggestion (h : Nat) :
    (inPassage «rav-pappa» = true ∧
     (context3ap19.drop 15).take 2 = ["עבדן", "מיתה"] ∧
     (words.drop 0).take 9 = ["תולדה", "דבור", "מאי", "ניהו", "אילימא", "אב", "י'", "ותולדה", "ט'"]) ∧
    (nearPair h → (fatalDepth h ↔ h = 10)) := by
  refine ⟨by decide, ?_⟩
  unfold nearPair fatalDepth
  omega

theorem classification (h : Nat) :
    (inPassage «rav-pappa» = true ∧
     (context3ap20.drop 2).take 6 = ["זה", "אב", "למיתה", "וזה", "אב", "לנזקין"] ∧
     (words.drop 9).take 6 = ["לא", "ט'", "כתיבי", "ולא", "י'", "כתיבי"]) ∧
    (nearPair h → ((h = 9 ∧ ¬ fatalDepth h) ∨ (h = 10 ∧ fatalDepth h))) := by
  refine ⟨by decide, ?_⟩
  unfold nearPair fatalDepth
  omega

end Talmud.PitDepthAndTwoPrimaryCases
