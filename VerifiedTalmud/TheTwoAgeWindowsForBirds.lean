import VerifiedTalmud.Catalog
/-! 22a:3–4, 22a:5–7, 22a:13–15. For Rabbi Elazar son of Rabbi Shimon’s comparison, isolate the proposed transfer of the one-sign threshold. With all other conditions fixed, precisely one separates the two numerical tests. The first teacher also has to account for the extra word. Take location at the altar as fixed. A location-only interpretation leaves the one-sign comparison available. The stronger reading made available by the additional word also distinguishes the count. Both permit two and only the former permits one in this model. Use young, transitional plumage and mature as the three stages in the text. The next side rebuts extending either permission by analogy. Both species fail at the transition, and at each other stage exactly one qualifies. -/
namespace Talmud.TheTwoAgeWindowsForBirds
open Catalog

def paragraph3 : List String := ["אי", "מה", "להלן", "בסימן", "אחד", "אף", "כאן", "בסימן", "אחד", "ת\"ל", "והקריבו"]
def paragraph4 : List String := ["ות\"ק", "וכי", "מאחר", "דנפקא", "לן", "מומלק", "והקטיר", "והקריבו", "למה", "לי"]
def paragraph5 : List String := ["אי", "לאו", "והקריבו", "הוה", "אמינא", "מאי", "כמשפט", "כמשפט", "חטאת", "העוף"]
def paragraph6 : List String := ["ואי", "משום", "ומלק", "והקטיר", "הוה", "אמינא", "מה", "הקטרה", "בראשו", "של", "מזבח", "אף", "מליקה", "בראשו", "של", "מזבח"]
def paragraph7 : List String := ["השתא", "דכתב", "רחמנא", "והקריבו", "דרוש", "ביה", "נמי", "הא"]
def paragraph13 : List String := ["מתני׳", "כשר", "בתורין", "פסול", "בבני", "יונה", "כשר", "בבני", "יונה", "פסול", "בתורין", "תחלת", "הציהוב", "בזה", "ובזה", "פסול:"]
def paragraph14 : List String := ["גמ׳", "ת\"ר", "תורין", "גדולים", "כשרים", "קטנים", "פסולים", "בני", "יונה", "קטנים", "כשרים", "גדולים", "פסולין", "נמצא", "כשר", "בתורין", "פסול", "בבני", "יונה", "כשר", "בבני", "יונה", "פסול", "בתורין"]
def paragraph15 : List String := ["תנו", "רבנן", "תורים", "גדולים", "ולא", "קטנים", "שיכול", "והלא", "דין", "הוא"]
def context22ap12 : List String := ["ותנא", "קמא", "ורבי", "אלעזר", "בר'", "שמעון", "ממול", "העורף", "מנא", "להו", "גמרי", "מליקה", "ממליקה:"]
def context21bp5 : List String := ["רבי", "אלעזר", "ברבי", "שמעון", "אומר", "(ויקרא", "ה,", "י)", "כמשפט", "כמשפט", "חטאת", "העוף", "מה", "להלן"]
def context22bp1 : List String := ["ומה", "בני", "יונה", "שלא", "הוכשרו", "בגדולים", "הוכשרו", "בקטנים", "תורים", "שהוכשרו", "בגדולים", "אינו", "דין", "שהוכשרו", "בקטנים", "ת\"ל", "(ויקרא", "א,", "יד)", "תורים", "גדולים", "ולא", "קטנים"]
def context22bp2 : List String := ["בני", "יונה", "קטנים", "ולא", "גדולים", "שיכול", "והלא", "דין", "הוא", "ומה", "תורים", "שלא", "הוכשרו", "בקטנים", "הוכשרו", "בגדולים", "בני", "יונה", "שהוכשרו", "בקטנים", "אינו", "דין", "שהוכשרו", "בגדולים", "תלמוד", "לומר", "בני", "יונה", "קטנים", "ולא", "גדולים"]
def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph13 ++ paragraph14 ++ paragraph15

inductive Stage where
  | young | changing | mature
  deriving DecidableEq
def fits (dove : Bool) (s : Stage) := if dove then s = .mature else s = .young
def enough (distinguished : Bool) (count : Nat) : Prop := (if distinguished then 2 else 1) ≤ count

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shimon» then decide ((context22ap12.drop 3).take 3 = ["אלעזר", "בר'", "שמעון"]) else
  false

theorem disanalogy (n : Nat) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (context21bp5.drop 8).take 4 = ["כמשפט", "כמשפט", "חטאת", "העוף"] ∧
     (words.drop 0).take 9 = ["אי", "מה", "להלן", "בסימן", "אחד", "אף", "כאן", "בסימן", "אחד"] ∧
     (words.drop 18).take 3 = ["והקריבו", "למה", "לי"]) ∧
    ((enough false n ∧ ¬enough true n) ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  simp [enough]
  omega

theorem interpretation (strong : Bool) :
    ((words.drop 28).take 3 = ["כמשפט", "חטאת", "העוף"] ∧
     (words.drop 42).take 5 = ["אף", "מליקה", "בראשו", "של", "מזבח"] ∧
     (words.drop 51).take 4 = ["דרוש", "ביה", "נמי", "הא"]) ∧
    (enough strong 2 ∧ (enough strong 1 ↔ strong = false)) := by
  refine ⟨by decide, ?_⟩
  cases strong <;> simp [enough]

theorem inBetween (s : Stage) :
    ((context22bp1.drop 19).take 4 = ["תורים", "גדולים", "ולא", "קטנים"] ∧
     (context22bp2.drop 0).take 5 = ["בני", "יונה", "קטנים", "ולא", "גדולים"] ∧
     (words.drop 66).take 5 = ["תחלת", "הציהוב", "בזה", "ובזה", "פסול:"] ∧
     (words.drop 73).take 11 = ["תורין", "גדולים", "כשרים", "קטנים", "פסולים", "בני", "יונה", "קטנים", "כשרים", "גדולים", "פסולין"] ∧
     (words.drop 97).take 4 = ["תורים", "גדולים", "ולא", "קטנים"]) ∧
    (¬(fits true s ∧ fits false s) ∧ ((fits true s ∨ fits false s) ↔ s ≠ .changing)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> simp [fits]

end Talmud.TheTwoAgeWindowsForBirds
