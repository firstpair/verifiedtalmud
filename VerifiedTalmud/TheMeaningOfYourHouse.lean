import VerifiedTalmud.Catalog
/-! 11b:7, 11b:10–11, 11b:14, 11b:15. Hold ordinary residential conditions fixed. Compare the rejected male sole-owner requirement to inclusion of the woman’s and partners’ houses. Rava uses the wording for the direction of entry. Separate coverage of the house by the affliction rules from the moral illustration about denying possession of tools. In that illustration the distinction concerns lending, independently of the number of owners. Use the preceding synagogue comparison. A dwelling for the attendant gives the same result under either view. The next proposal separately holds its absence fixed. In this alternative compare the village with the large city by identifiable local ownership. Serving an unrestricted public defeats the proposed local-partner analogy. -/
namespace Talmud.TheMeaningOfYourHouse
open Catalog

def paragraph7 : List String := ["ת\"ר", "בית", "הכנסת", "ובית", "האשה", "ובית", "השותפין", "חייבת", "במזוזה", "פשיטא", "מהו", "דתימא", "ביתך", "ולא", "ביתה", "ביתך", "ולא", "בתיהם", "קמשמע", "לן"]
def paragraph10 : List String := ["תניא", "אידך", "בית", "הכנסת", "ובית", "השותפין", "ובית", "האשה", "מטמאין", "בנגעים", "פשיטא", "מהו", "דתימא", "(ויקרא", "יד,", "לה)", "ובא", "אשר", "לו", "הבית", "לו", "ולא", "לה", "לו", "ולא", "להן", "קמ\"ל"]
def paragraph11 : List String := ["ואימא", "ה\"נ", "אמר", "קרא", "(ויקרא", "יד,", "לד)", "בבית", "ארץ", "אחוזתכם", "אלא", "לו", "למה", "לי", "מי", "שמייחד", "ביתו", "לו", "שאינו", "רוצה", "להשאיל", "כליו", "ואומר", "שאין", "לו", "הקב\"ה", "מפרסמו", "כשמפנה", "את", "ביתו", "פרט", "למשאיל", "כליו", "לאחרים"]
def paragraph14 : List String := ["ואיבעית", "אימא", "הא", "והא", "רבנן", "ולא", "קשיא", "הא", "דאית", "בה", "בית", "דירה", "הא", "דלית", "בה", "בית", "דירה"]
def paragraph15 : List String := ["ואי", "בעית", "אימא", "הא", "והא", "דלית", "בה", "בית", "דירה"]
def context11bp9 : List String := ["אלא", "ביתך", "למה", "לי", "כדרבא", "דאמר", "רבא", "דרך", "ביאתך", "וכי", "עקר", "איניש", "כרעיה", "דימינא", "עקר", "ברישא"]
def context11bp13 : List String := ["לא", "קשיא", "הא", "ר\"מ", "הא", "רבנן", "דתניא", "בית", "הכנסת", "שיש", "בה", "בית", "דירה", "לחזן", "הכנסת", "חייב", "במזוזה", "ושאין", "בה", "בית", "דירה", "ר\"מ", "מחייב", "וחכמים", "פוטרין"]
def context11bp8 : List String := ["ואימא", "הכי", "נמי", "אמר", "קרא", "(דברים", "יא,", "כא)", "למען", "ירבו", "ימיכם", "וימי", "בניכם", "הני", "בעו", "חיי", "והני", "לא", "בעו", "חיי"]
def context11bp12 : List String := ["ובית", "הכנסת", "מי", "מטמא", "בנגעים", "והתניא", "יכול", "יהיו", "בתי", "כנסיות", "ובתי", "מדרשות", "מטמאין", "בנגעים", "ת\"ל", "ובא", "אשר", "לו", "הבית", "מי", "שמיוחד", "לו", "יצאו", "אלו", "שאין", "מיוחדין", "לו"]
def context12ap1 : List String := ["והא", "דכרכים", "והא", "דכפרים"]
def words : List String := paragraph7 ++ paragraph10 ++ paragraph11 ++ paragraph14 ++ paragraph15

def dwelling (hasResidence meir : Bool) := hasResidence || meir
def heldLocally (village openToAll : Bool) := village && !openToAll

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context11bp9.drop 4).take 3 = ["כדרבא", "דאמר", "רבא"]) else
  if p = «rabbi-meir» then decide ((context11bp13.drop 21).take 2 = ["ר\"מ", "מחייב"]) else
  false

theorem grammaticalObjection (male sole : Bool) :
    (inPassage «rava» = true ∧
     (context11bp8.drop 13).take 7 = ["הני", "בעו", "חיי", "והני", "לא", "בעו", "חיי"] ∧
     (words.drop 12).take 6 = ["ביתך", "ולא", "ביתה", "ביתך", "ולא", "בתיהם"]) ∧
    ((male && sole) ≠ true ↔ male = false ∨ sole = false) := by
  refine ⟨by decide, ?_⟩
  cases male <;> cases sole <;> decide

theorem twoUsesOfOwnership (possesses lends : Bool) :
    ((context11bp12.drop 22).take 5 = ["יצאו", "אלו", "שאין", "מיוחדין", "לו"] ∧
     (words.drop 40).take 6 = ["לו", "ולא", "לה", "לו", "ולא", "להן"] ∧
     (words.drop 65).take 4 = ["שאינו", "רוצה", "להשאיל", "כליו"]) ∧
    ((possesses && !lends) ≠ possesses ↔ possesses = true ∧ lends = true) := by
  refine ⟨by decide, ?_⟩
  cases possesses <;> cases lends <;> decide

theorem sextonsDwelling (res : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 88).take 10 = ["הא", "דאית", "בה", "בית", "דירה", "הא", "דלית", "בה", "בית", "דירה"]) ∧
    (dwelling res true ≠ dwelling res false ↔ res = false) := by
  refine ⟨by decide, ?_⟩
  cases res <;> decide

theorem villageAndCity (village allComers : Bool) :
    ((context12ap1.drop 0).take 4 = ["והא", "דכרכים", "והא", "דכפרים"] ∧
     (words.drop 101).take 6 = ["הא", "והא", "דלית", "בה", "בית", "דירה"]) ∧
    (heldLocally village allComers = false ↔ village = false ∨ allComers = true) := by
  refine ⟨by decide, ?_⟩
  cases village <;> cases allComers <;> decide

end Talmud.TheMeaningOfYourHouse
