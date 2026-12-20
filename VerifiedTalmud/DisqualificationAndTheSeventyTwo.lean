import VerifiedTalmud.Catalog
/-! 12b:4–5, 12b:8, 12b:13–15, 12b:16–19, 12b:20–22. In Ulla’s example the person acts deliberately and can return voluntarily. In the example transmitted through Rabbi Yirmeya and Rabbi Abbahu neither is so. Each has a proposed ground for disqualification absent from the other. Model ben Azzai’s explanation by indexing the elders from zero to seventy-one. Agreement with the first is equivalent to agreement of every pair in the group. Test the attempted defense of Rav Huna’s explanation of ben Azzai. When both counts are two, any single count-based test gives the same verdict. Treat atonement and a fixed time as distinct potential objections. A comparison surviving at least one route can fail on both only when both objections apply. For the first answer only, compare ben Azzai’s refusal to use this objection with allowing it to exclude the burnt offering from the common inference. A later answer appeals to tradition. -/
namespace Talmud.DisqualificationAndTheSeventyTwo
open Catalog

def paragraph4 : List String := ["וצריכי", "דאי", "אשמעינן", "קמייתא", "משום", "דהוא", "דחי", "נפשיה", "בידים", "אבל", "הכא", "דממילא", "אידחי", "כישן", "דמי"]
def paragraph5 : List String := ["ואי", "אשמעינן", "הכא", "משום", "דאין", "בידו", "לחזור", "אבל", "הכא", "דיש", "בידו", "לחזור", "אימא", "לא", "צריכא"]
def paragraph8 : List String := ["אמר", "שמעון", "בן", "עזאי", "מקובלני", "מפי", "שבעים", "ושנים", "זקן", "כו':", "למה", "לי", "למתנא", "שבעים", "ושנים", "זקן", "דכולהו", "בחדא", "שיטתא", "הוו", "קיימי:"]
def paragraph13 : List String := ["האי", "נמי", "לאחר", "הקטרת", "אימורים", "הוא", "דכתיב"]
def paragraph14 : List String := ["תרי", "הוא", "כתיבי"]
def paragraph15 : List String := ["גבי", "אשם", "נמי", "תרי", "הוא", "כתיבי"]
def paragraph16 : List String := ["אלא", "בן", "עזאי", "בקל", "וחומר", "מייתי", "לה", "ומה", "חטאת", "שאינה", "כליל", "שחטה", "שלא", "לשמה", "פסולה", "עולה", "שהיא", "כליל", "לא", "כל", "שכן"]
def paragraph17 : List String := ["מה", "לחטאת", "שכן", "מכפרת"]
def paragraph18 : List String := ["פסח", "יוכיח"]
def paragraph19 : List String := ["מה", "לפסח", "שכן", "זמנו", "קבוע"]
def paragraph20 : List String := ["חטאת", "תוכיח", "וחזר", "הדין", "לא", "ראי", "זה", "כראי", "זה", "ולא", "ראי", "זה", "כראי", "זה", "הצד", "השוה", "שבהן", "שהן", "קדשים", "ושחטן", "שלא", "לשמן", "פסול", "אף", "אני", "אביא", "עולה", "שהיא", "קדשים", "ושחטה", "שלא", "לשמה", "פסולה"]
def paragraph21 : List String := ["מה", "להצד", "השוה", "שבהן", "שיש", "בהן", "צד", "כרת"]
def paragraph22 : List String := ["בן", "עזאי"]
def context12bp2 : List String := ["אמר", "עולא", "אמר", "רבי", "יוחנן", "אכל", "חלב", "והפריש", "קרבן", "והמיר", "דת", "וחזר", "בו", "הואיל", "ונדחה", "ידחה"]
def context12bp3 : List String := ["איתמר", "נמי", "אמר", "ר'", "ירמיה", "אמר", "רבי", "אבהו", "אמר", "רבי", "יוחנן", "אכל", "חלב", "והפריש", "קרבן", "ונשתטה", "וחזר", "ונשתפה", "הואיל", "ונדחה", "ידחה"]
def context12bp10 : List String := ["אמר", "רב", "הונא", "מאי", "טעמא", "דבן", "עזאי", "(ויקרא", "א,", "יג)", "עולה", "הוא", "אשה", "ריח", "ניחוח", "לה'", "היא", "לשמה", "כשרה", "שלא", "לשמה", "פסולה"]
def context13ap1 : List String := ["צד", "כרת", "לא", "פריך"]
def words : List String := paragraph4 ++ paragraph5 ++ paragraph8 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph21 ++ paragraph22

def grounds (chosen canReturn : Bool) := (chosen, !canReturn)
def unanimous (vote : Nat → Bool) := ∀ i, i < 72 → vote i = vote 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context12bp2.drop 3).take 2 = ["רבי", "יוחנן"]) else
  if p = «ulla» then decide ((context12bp2.drop 1).take 1 = ["עולא"]) else
  if p = «rabbi-yirmeyah» then decide ((context12bp3.drop 4).take 1 = ["ירמיה"]) else
  if p = «rabbi-abahu» then decide ((context12bp3.drop 6).take 2 = ["רבי", "אבהו"]) else
  if p = «shimon-b-azzai» then decide ((words.drop 31).take 3 = ["שמעון", "בן", "עזאי"]) else
  if p = «rav-huna» then decide ((context12bp10.drop 1).take 2 = ["רב", "הונא"]) else
  false

theorem independentReasons :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (context12bp2.drop 9).take 4 = ["והמיר", "דת", "וחזר", "בו"] ∧
     (context12bp3.drop 15).take 3 = ["ונשתטה", "וחזר", "ונשתפה"] ∧
     (words.drop 5).take 4 = ["דהוא", "דחי", "נפשיה", "בידים"] ∧
     (words.drop 18).take 4 = ["משום", "דאין", "בידו", "לחזור"]) ∧
    (grounds true true = (true, false) ∧ grounds false false = (false, true) ∧ grounds true true ≠ grounds false false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem oneView (v : Nat → Bool) :
    (inPassage «shimon-b-azzai» = true ∧
     (words.drop 36).take 3 = ["שבעים", "ושנים", "זקן"] ∧
     (words.drop 46).take 4 = ["דכולהו", "בחדא", "שיטתא", "הוו"]) ∧
    (unanimous v ↔ ∀ i j, i < 72 → j < 72 → v i = v j) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h i j hi hj
    exact (h i hi).trans (h j hj).symm
  · intro h i hi
    exact h i 0 hi (by decide)

theorem twoOccurrences (test : Nat → Bool) (burnt guilt : Nat) :
    (inPassage «rav-huna» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     (words.drop 53).take 3 = ["לאחר", "הקטרת", "אימורים"] ∧
     (words.drop 58).take 3 = ["תרי", "הוא", "כתיבי"] ∧
     (words.drop 61).take 6 = ["גבי", "אשם", "נמי", "תרי", "הוא", "כתיבי"]) ∧
    (burnt = 2 → guilt = 2 → test burnt = test guilt) := by
  refine ⟨by decide, ?_⟩
  intro a b
  rw [a,b]

theorem switchOfExample (atonement fixed : Bool) :
    (inPassage «shimon-b-azzai» = true ∧
     (words.drop 82).take 3 = ["עולה", "שהיא", "כליל"] ∧
     (words.drop 90).take 2 = ["שכן", "מכפרת"] ∧
     (words.drop 92).take 2 = ["פסח", "יוכיח"] ∧
     (words.drop 96).take 3 = ["שכן", "זמנו", "קבוע"]) ∧
    ((!atonement || !fixed) = false ↔ atonement = true ∧ fixed = true) := by
  refine ⟨by decide, ?_⟩
  cases atonement <;> cases fixed <;> decide

theorem sharedObjection (base karet : Bool) :
    (inPassage «shimon-b-azzai» = true ∧
     (context13ap1.drop 0).take 4 = ["צד", "כרת", "לא", "פריך"] ∧
     (words.drop 113).take 5 = ["הצד", "השוה", "שבהן", "שהן", "קדשים"] ∧
     (words.drop 136).take 4 = ["שיש", "בהן", "צד", "כרת"] ∧
     (words.drop 140).take 2 = ["בן", "עזאי"]) ∧
    ((base && !karet) ≠ base ↔ base = true ∧ karet = true) := by
  refine ⟨by decide, ?_⟩
  cases base <;> cases karet <;> decide

end Talmud.DisqualificationAndTheSeventyTwo
