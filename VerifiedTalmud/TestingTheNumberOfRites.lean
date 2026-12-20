import VerifiedTalmud.Catalog
/-! 60a:1, 60a:3–4, 60a:8–10, 60a:11–12, 60a:13–14. Encode Rabbi Meir’s first-expression rule and Rabbi Yosei’s inclusion of the ending in a single rite. A new rite has independent force under either view. Only one order in one rite distinguishes them. Collapse the first three rites to whether an earlier fault has occurred. In the reading listing alternative points of failure, the last rite changes the outcome exactly if the earlier rites were valid and this one fails. If the first intent was already wrong, the later correct intent never cures it. Thus a parallel clause may be redundant in the two-rite reading. Take the clause about unfit diners in one rite. The contrary reading for the opening clause is possible exactly without a uniformity requirement. Compare adding unfit diners at slaughter, when a fit part suffices, with adding them at sprinkling where the new intent is irrelevant. In the former case the fit group remains among the intended diners. Neither identifies the opening clause. -/
namespace Talmud.TestingTheNumberOfRites
open Catalog

def paragraph1 : List String := ["או", "דילמא", "בשתי", "עבודות", "תנן", "ואפי'", "לר'", "מאיר", "דאמר", "תפוס", "לשון", "ראשון", "הני", "מילי", "בעבודה", "אחת", "אבל", "בשתי", "עבודות", "מודה", "דמיפסיל"]
def paragraph3 : List String := ["ת\"ש", "הפסח", "ששחטו", "שלא", "לשמו", "וקבל", "והלך", "וזרק", "שלא", "לשמו", "היכי", "דמי", "אי", "נימא", "כדקתני", "למה", "לי", "עד", "דמחשב", "לכולהו", "מקמייתא", "איפסיל", "ליה"]
def paragraph4 : List String := ["אלא", "לאו", "הכי", "קתני", "הפסח", "ששחטו", "שלא", "לשמו", "אי", "נמי", "שחטו", "לשמו", "וקבל", "והלך", "וזרק", "שלא", "לשמו", "אי", "נמי", "שחטו", "וקבל", "והלך", "לשמו", "וזרק", "שלא", "לשמו", "דהויא", "לה", "שתי", "עבודות"]
def paragraph8 : List String := ["ת\"ש", "או", "שלא", "לשמו", "ולשמו", "פסול", "היכי", "דמי", "אי", "נימא", "בשתי", "עבודות", "השתא", "לשמו", "ושלא", "לשמו", "אמרת", "פסול", "שלא", "לשמו", "ולשמו", "מיבעיא"]
def paragraph9 : List String := ["אלא", "לאו", "בעבודה", "אחת", "ומדסיפא", "בעבודה", "אחת", "רישא", "נמי", "בעבודה", "אחת"]
def paragraph10 : List String := ["לא", "לעולם", "בשתי", "עבודות", "ובדין", "הוא", "דלא", "איצטריך", "ליה", "ואיידי", "דתנא", "לשמו", "ושלא", "לשמו", "תנא", "נמי", "שלא", "לשמו", "ולשמו"]
def paragraph11 : List String := ["תא", "שמע", "שחטו", "שלא", "לאוכליו", "ושלא", "למנויו", "לערלים", "ולטמאין", "פסול", "הכא", "פשיטא", "בעבודה", "אחת", "ומדסיפא", "בעבודה", "אחת", "רישא", "נמי", "בעבודה", "אחת"]
def paragraph12 : List String := ["מידי", "איריא", "הא", "כדאיתא", "והא", "כדאיתא", "סיפא", "בעבודה", "אחת", "רישא", "אי", "בעבודה", "אחת", "אי", "בשתי", "עבודות"]
def paragraph13 : List String := ["תא", "שמע", "לאוכליו", "ושלא", "לאוכליו", "כשר", "היכי", "דמי", "אי", "נימא", "בשתי", "עבודות", "וטעמא", "דחשיב", "בזריקה", "דאין", "מחשבת", "אוכלין", "בזריקה"]
def paragraph14 : List String := ["הא", "בעבודה", "אחת", "כגון", "בשחיטה", "דמהניא", "ביה", "מחשבת", "אוכלין", "פסול", "והא", "קיימא", "לן", "מקצת", "אוכלין", "לא", "פסלא"]
def context59bp13 : List String := ["גמ׳", "בעי", "רב", "פפא", "בעבודה", "אחת", "תנן", "או", "בשתי", "עבודות", "תנן"]
def context59bp14 : List String := ["בעבודה", "אחת", "תנן", "ורבי", "יוסי", "היא", "דאמר", "אף", "בגמר", "דבריו", "אדם", "נתפס"]
def context59bp15 : List String := ["דאי", "ר\"מ", "הא", "אמר", "תפוס", "לשון", "ראשון"]
def context60bp1 : List String := ["אלא", "לאו", "בעבודה", "אחת", "ומדסיפא", "בעבודה", "אחת", "רישא", "נמי", "בעבודה", "אחת"]
def context60bp2 : List String := ["מידי", "איריא", "הא", "כדאיתא", "והא", "כדאיתא", "סיפא", "בעבודה", "אחת", "ורישא", "או", "בעבודה", "אחת", "או", "בשתי", "עבודות"]
def words : List String := paragraph1 ++ paragraph3 ++ paragraph4 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14

def spoils (two countEnd wrongFirst wrongLast : Bool) :=
  wrongFirst || ((two || countEnd) && wrongLast)
def compatible (requireSame firstTwo laterTwo : Bool) :=
  !requireSame || (firstTwo == laterTwo)
def forDiners (someFit mixedAtSlaughter : Bool) :=
  someFit && (!mixedAtSlaughter || someFit)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context59bp13.drop 1).take 3 = ["בעי", "רב", "פפא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((context59bp14.drop 3).take 2 = ["ורבי", "יוסי"]) else
  if p = «rabbi-meir» then decide ((context59bp15.drop 0).take 2 = ["דאי", "ר\"מ"]) else
  false

theorem separatingCase (t f l : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 14).take 7 = ["בעבודה", "אחת", "אבל", "בשתי", "עבודות", "מודה", "דמיפסיל"]) ∧
    (spoils t false f l ≠ spoils t true f l ↔ t = false ∧ f = false ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases f <;> cases l <;> decide

theorem laterActs (e l : Bool) :
    ((words.drop 36).take 8 = ["למה", "לי", "עד", "דמחשב", "לכולהו", "מקמייתא", "איפסיל", "ליה"] ∧
     (words.drop 61).take 9 = ["אי", "נמי", "שחטו", "וקבל", "והלך", "לשמו", "וזרק", "שלא", "לשמו"]) ∧
    (spoils true false e l ≠ e ↔ e = false ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases l <;> decide

theorem reverseOrder (t c : Bool) :
    ((words.drop 92).take 4 = ["שלא", "לשמו", "ולשמו", "מיבעיא"] ∧
     (words.drop 100).take 7 = ["ומדסיפא", "בעבודה", "אחת", "רישא", "נמי", "בעבודה", "אחת"] ∧
     (words.drop 116).take 5 = ["ואיידי", "דתנא", "לשמו", "ושלא", "לשמו"]) ∧
    (spoils t c true false = true ∧ spoils t c true false = spoils false c true false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases c <;> decide

theorem independentClauses (s : Bool) :
    ((words.drop 136).take 4 = ["הכא", "פשיטא", "בעבודה", "אחת"] ∧
     (words.drop 149).take 4 = ["הא", "כדאיתא", "והא", "כדאיתא"]) ∧
    (compatible s true false = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem partFit (f : Bool) :
    ((context60bp1.drop 4).take 7 = ["ומדסיפא", "בעבודה", "אחת", "רישא", "נמי", "בעבודה", "אחת"] ∧
     (context60bp2.drop 6).take 10 = ["סיפא", "בעבודה", "אחת", "ורישא", "או", "בעבודה", "אחת", "או", "בשתי", "עבודות"] ∧
     (words.drop 178).take 4 = ["דאין", "מחשבת", "אוכלין", "בזריקה"] ∧
     (words.drop 192).take 7 = ["והא", "קיימא", "לן", "מקצת", "אוכלין", "לא", "פסלא"]) ∧
    (forDiners f true = forDiners f false ∧ (forDiners f true = true ↔ f = true)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TestingTheNumberOfRites
