import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 104a:10–13. Verify the sequences of letters in the homily. Normalize final consonants to medial forms. -/
namespace Talmud.TwoAlphabetPairingsInTheHomily
open Catalog

def paragraph10 : List String := ["א\"ת", "ב\"ש", "אותי", "תעב", "אתאוה", "לו", "ב\"ש", "בי", "לא", "חשק", "שמי", "יחול", "עליו", "ג\"ר", "גופו", "טימא", "ארחם", "עליו", "ד\"ק", "דלתותי", "נעל", "קרניו", "לא", "אגדע", "עד", "כאן", "מדת", "רשעים"]
def paragraph11 : List String := ["אבל", "מדת", "צדיקים", "א\"ת", "ב\"ש", "אם", "אתה", "בוש", "ג\"ר", "ד\"ק", "אם", "אתה", "עושה", "כן", "גור", "בדוק", "ה\"ץ", "ו\"ף", "חציצה", "הוי", "בינך", "לאף", "ז\"ע", "ח\"ס", "ט\"ן", "ואין", "אתה", "מזדעזע", "מן", "השטן", "י\"ם", "כ\"ל", "אמר", "[שר", "של]", "גיהנם", "לפני", "הקב\"ה", "רבונו", "של", "עולם", "לים", "כל"]
def paragraph12 : List String := ["אמר", "הקב\"ה", "אח\"ס", "בט\"ע", "גי\"ף", "אני", "חס", "עליהם", "מפני", "שבעטו", "בגי\"ף", "דכ\"ץ", "דכים", "הם", "כנים", "הם", "צדיקים", "הם", "הל\"ק", "אין", "לך", "חלק", "בהן", "ומרז\"ן", "ש\"ת", "אמר", "גיהנם", "לפניו", "רבונו", "של", "עולם", "מרי", "זניני", "מזרעו", "של", "שת"]
def paragraph13 : List String := ["א\"ל", "א\"ל", "ב\"ם", "ג\"ן", "ד\"ס", "להיכן", "אוליכן", "לגן", "הדס", "ה\"ע", "ו\"ף", "אמר", "גיהנם", "לפני", "הקב\"ה", "רבונו", "של", "עולם", "עיף", "אנכי", "ז\"ץ", "ח\"ק", "הללו", "זרעו", "של", "יצחק", "ט\"ר", "י\"ש", "כ\"ת", "טר", "יש", "לי", "כיתות", "כיתות", "של", "עובדי", "כוכבים", "שאני", "נותן", "לך:"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
def alphabet := "אבגדהוזחטיכלמנסעפצקרשת".toList
def left := alphabet.take 11
def right := alphabet.drop 11
def reflected := left.zip right.reverse
def shifted := left.zip right

def inPassage (p : Person) : Bool :=
  if p = «satan» then decide ((words.drop 57).take 1 = ["השטן"]) else
  if p = «seth» then decide ((words.drop 106).take 1 = ["שת"]) else
  if p = «isaac» then decide ((words.drop 132).take 1 = ["יצחק"]) else
  false

theorem textualCase  :
    (inPassage «satan» = true ∧
     (words.drop 0).take 4 = ["א\"ת", "ב\"ש", "אותי", "תעב"] ∧
     (words.drop 13).take 3 = ["ג\"ר", "גופו", "טימא"] ∧
     (words.drop 18).take 3 = ["ד\"ק", "דלתותי", "נעל"] ∧
     (words.drop 28).take 5 = ["אבל", "מדת", "צדיקים", "א\"ת", "ב\"ש"] ∧
     (words.drop 44).take 2 = ["ה\"ץ", "ו\"ף"] ∧
     (words.drop 50).take 3 = ["ז\"ע", "ח\"ס", "ט\"ן"] ∧
     (words.drop 57).take 3 = ["השטן", "י\"ם", "כ\"ל"]) ∧
    (reflected = "אבגדהוזחטיכ".toList.zip "תשרקצפעסנמל".toList ∧ reflected.length = 11) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «seth» = true ∧
     inPassage «isaac» = true ∧
     (words.drop 73).take 3 = ["אח\"ס", "בט\"ע", "גי\"ף"] ∧
     (words.drop 82).take 1 = ["דכ\"ץ"] ∧
     (words.drop 89).take 1 = ["הל\"ק"] ∧
     (words.drop 104).take 3 = ["מזרעו", "של", "שת"] ∧
     (words.drop 108).take 4 = ["א\"ל", "ב\"ם", "ג\"ן", "ד\"ס"] ∧
     (words.drop 116).take 2 = ["ה\"ע", "ו\"ף"] ∧
     (words.drop 127).take 9 = ["ז\"ץ", "ח\"ק", "הללו", "זרעו", "של", "יצחק", "ט\"ר", "י\"ש", "כ\"ת"]) ∧
    (alphabet[0]? = some 'א' ∧ alphabet[7]? = some 'ח' ∧ alphabet[14]? = some 'ס' ∧ shifted = "אבגדהוזחטיכ".toList.zip "למנסעפצקרשת".toList ∧ shifted.filter (fun p => reflected.contains p) = [('ו','פ')]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoAlphabetPairingsInTheHomily
