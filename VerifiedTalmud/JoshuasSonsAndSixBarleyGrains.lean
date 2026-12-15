import VerifiedTalmud.Catalog
/-! 93a:18–19. The first flag marks that his sons married women unfit for the priesthood, the second that he protested. He was punished because he did not protest. The number is how many are given, the flag whether they are measures rather than grains. Six grains would be a meagre gift, unlike Boaz, so the verse must mean measures. -/
namespace Talmud.JoshuasSonsAndSixBarleyGrains
open Catalog

def paragraph18 : List String := ["מאי", "טעמא", "איענש", "אמר", "רב", "פפא", "שהיו", "בניו", "נושאין", "נשים", "שאינן", "הגונות", "לכהונה", "ולא", "מיחה", "בהן", "שנאמר", "(זכריה", "ג,", "ג)", "ויהושע", "היה", "לבוש", "בגדים", "צואים", "וכי", "דרכו", "של", "יהושע", "ללבוש", "בגדים", "צואים", "אלא", "מלמד", "שהיו", "בניו", "נושאים", "נשים", "שאינן", "הגונות", "לכהונה", "ולא", "מיחה", "בהן"]
def paragraph19 : List String := ["אמר", "רבי", "תנחום", "דרש", "בר", "קפרא", "בציפורי", "מאי", "דכתיב", "(רות", "ג,", "יז)", "שש", "השעורים", "האלה", "נתן", "לי", "מאי", "שש", "השעורים", "אילימא", "שש", "שעורים", "ממש", "וכי", "דרכו", "של", "בועז", "ליתן", "מתנה", "שש", "שעורים"]

def words : List String := paragraph18 ++ paragraph19
abbrev punished (sonsMarriedUnfit protested : Bool) : Bool := sonsMarriedUnfit && !protested
abbrev isMeagre (count : Nat) (measures : Bool) : Bool := !measures && decide (count ≤ 6)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 3).take 3 = ["אמר", "רב", "פפא"]) else
  if p = «joshua-the-high-priest» then decide ((words.drop 20).take 3 = ["ויהושע", "היה", "לבוש"]) else
  if p = «rabbi-tanchum» then decide ((words.drop 44).take 3 = ["אמר", "רבי", "תנחום"]) else
  if p = «bar-kappara» then decide ((words.drop 47).take 3 = ["דרש", "בר", "קפרא"]) else
  if p = «boaz» then decide ((words.drop 70).take 2 = ["של", "בועז"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «joshua-the-high-priest» = true ∧
     inPassage «rabbi-tanchum» = true ∧
     inPassage «bar-kappara» = true ∧
     inPassage «boaz» = true ∧
     (words.drop 6).take 10 = ["שהיו", "בניו", "נושאין", "נשים", "שאינן", "הגונות", "לכהונה", "ולא", "מיחה", "בהן"]) ∧
    (punished true p = !p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     inPassage «joshua-the-high-priest» = true ∧
     inPassage «rabbi-tanchum» = true ∧
     inPassage «bar-kappara» = true ∧
     inPassage «boaz» = true ∧
     (words.drop 68).take 8 = ["וכי", "דרכו", "של", "בועז", "ליתן", "מתנה", "שש", "שעורים"]) ∧
    (isMeagre 6 false = true ∧ isMeagre 6 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JoshuasSonsAndSixBarleyGrains
