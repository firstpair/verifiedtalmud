import VerifiedTalmud.Catalog
/-! 6a:10–12, 6a:13–14, 6a:15–16, 6a:17–19, 6a:20–21, 6a:22. Within Rav Pappa’s listed species both pairs have firstborn rules. In the second pair the distinction in sanctity raised in the exchange with Rabbi Yosei HaGelili also crosses the dietary boundary. Keep shared firstborn status and shared dietary category as the two possible connections. Cow and horse share neither. The questions concerning partial marks remain conditional. The narrower readings restrict the positive clause to cow and donkey. Check the difference from counting any maternal marks without claiming a final ruling on the horse. In the two comparisons of this passage the latter pair lacks both horns and divided hooves. Such common features could suggest mere variation in color. Keep them distinct from identifying marks. In the anonymous rule follow the mother in both directions, independently of the firstborn dilemma. In the baraita’s first reading and its continuation the exclusion concerns the clean-looking offspring of an unclean mother. This leaves the ensuing disagreement separate. -/
namespace Talmud.MarksAcrossSpecies
open Catalog

def paragraph10 : List String := ["איבעיא", "להו", "פרה", "שילדה", "מין", "חמור", "ויש", "בו", "מקצת", "סימנין", "מהו"]
def paragraph11 : List String := ["עז", "שילדה", "מין", "רחל", "ורחל", "שילדה", "מין", "עז", "דכי", "יש", "מקצת", "סימנין", "חייבת", "בבכורה", "דהא", "טהורה", "והא", "טהורה", "הא", "קדושת", "הגוף", "והא", "קדושת", "הגוף"]
def paragraph12 : List String := ["הכא", "דהא", "טמאה", "והא", "טהורה", "הא", "קדושת", "הגוף", "והא", "קדושת", "דמים", "לא", "או", "דלמא", "כיון", "דאידי", "ואידי", "בני", "מיקדש", "בבכורה", "קדוש"]
def paragraph13 : List String := ["ואת\"ל", "כיון", "דאידי", "ואידי", "מיקדש", "בבכורה", "קדוש", "חמור", "שילדה", "מין", "סוס", "מהו", "הכא", "ודאי", "לא", "בת", "מיקדש", "בבכורה", "הוא", "או", "דלמא", "כיון", "דמין", "טמאה", "הוא", "קדוש"]
def paragraph14 : List String := ["אם", "תמצא", "לומר", "כיון", "דמין", "טמאה", "הוא", "קדוש", "פרה", "שילדה", "מין", "סוס", "מהו", "הכא", "ודאי", "הא", "טהורה", "והא", "טמאה", "הא", "בת", "מיקדש", "בבכורה", "והא", "לא", "בת", "מיקדש", "בבכורה", "או", "דלמא", "סימנין", "מילתא", "היא"]
def paragraph15 : List String := ["תא", "שמע", "בהמה", "טהורה", "שילדה", "מין", "בהמה", "טמאה", "פטורה", "מן", "הבכורה", "אם", "יש", "בו", "מקצת", "סימנין", "חייבת", "בבכורה", "מאי", "לאו", "אפי'", "פרה", "שילדה", "מין", "סוס", "לא", "פרה", "שילדה", "מין", "חמור"]
def paragraph16 : List String := ["ת\"ש", "פרה", "שילדה", "מין", "חמור", "וחמור", "שילדה", "מין", "סוס", "פטורה", "מן", "הבכורה", "אם", "יש", "בו", "מקצת", "סימנין", "חייבת", "בבכורה", "מאי", "לאו", "אתרוייהו", "לא", "אפרה", "שילדה", "מין", "חמור"]
def paragraph17 : List String := ["אבל", "חמור", "שילדה", "מין", "סוס", "למאי", "קתני", "לה", "לפטורא", "פשיטא", "השתא", "ומה", "פרה", "שילדה", "מין", "חמור", "דאידי", "ואידי", "בני", "מיקדש", "בבכורה", "נינהו", "אמרת", "אם", "יש", "בו", "מקצת", "סימנין", "אין", "ואי", "לא", "לא", "חמור", "שילדה", "מין", "סוס", "מיבעיא"]
def paragraph18 : List String := ["איצטריך", "ס\"ד", "התם", "הוא", "דיש", "לה", "קרנים", "והא", "אין", "לה", "קרנים", "הא", "פרסותיה", "סדוקות", "והא", "פרסותיה", "קלוטות"]
def paragraph19 : List String := ["אבל", "הכא", "דאידי", "ואידי", "אין", "לה", "קרנים", "אידי", "ואידי", "פרסותיה", "קלוטות", "אימא", "חמור", "אדום", "בעלמא", "הוא", "קמשמע", "לן:"]
def paragraph20 : List String := ["ומה", "הן", "באכילה", "כו':", "למה", "לי", "למיתני", "שהיוצא"]
def paragraph21 : List String := ["סימנא", "בעלמא", "הוא", "דלא", "תיחלף", "לך", "דלא", "תימא", "זיל", "בתריה", "דידיה", "והאי", "טהור", "מעליא", "הוא", "והאי", "טמא", "מעליא", "הוא", "אלא", "זיל", "בתר", "אימיה"]
def paragraph22 : List String := ["מנא", "הני", "מילי", "דתנו", "רבנן", "(ויקרא", "יח)", "אך", "את", "זה", "לא", "תאכלו", "ממעלי", "הגרה", "וממפריסי", "הפרסה", "יש", "לך", "שהוא", "מעלה", "גרה", "ומפריס", "פרסה", "ואי", "אתה", "אוכלו", "ואיזה", "זה", "טהור", "שנולד", "מן", "הטמא", "או", "אינו", "אלא", "טמא", "הנולד", "מן", "הטהור", "ומאי", "ממעלי", "הגרה", "וממפריסי", "הפרסה"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph21 ++ paragraph22
def context6ap6 : List String := ["אמר", "רב", "פפא", "(שמות", "לד,", "יט)", "כל", "מקנך", "תזכר", "כלל", "שור", "ושה", "וחמור", "פרט", "כלל", "ופרט", "אין", "בכלל", "אלא", "מה", "שבפרט", "שור", "ושה", "וחמור", "אין", "מידי", "אחרינא", "לא"]
def context6ap7 : List String := ["ורבי", "יוסי", "הגלילי", "פטר", "הפסיק", "הענין", "ורבנן", "וי\"ו", "הדר", "ערבי'", "קרא"]
def context6ap9 : List String := ["ורבנן", "איידי", "דהא", "קדושת", "דמים", "והא", "קדושת", "הגוף", "פסיק", "להו", "והדר", "עריב", "להו"]
def context6bp1 : List String := ["הכי", "קאמר", "דבר", "הבא", "ממעלי", "הגרה", "וממפריסי", "הפרסה", "לא", "תיכול", "ת\"ל", "(ויקרא", "יא", "ד)", "גמל", "טמא", "הוא", "הוא", "טמא", "ואין", "טמא", "הנולד", "מן", "הטהור", "טמא", "אלא", "טהור"]
inductive Kind where
  | cow | goat | sheep | donkey | horse
  deriving DecidableEq
def clean (k : Kind) := k != .donkey && k != .horse
def firstborn (k : Kind) := k != .horse
def bridge (a b : Kind) := (firstborn a && firstborn b) || (clean a == clean b)
def narrow (a b : Kind) (marks : Bool) := marks && firstborn a && firstborn b
def horns (k : Kind) := clean k
def splitHoof (k : Kind) := clean k
def allowed (mother _looksLike : Kind) := clean mother
def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context6ap6.drop 0).take 3 = ["אמר", "רב", "פפא"]) else
  if p = «rabbi-yose-hagelili» then decide ((context6ap7.drop 0).take 3 = ["ורבי", "יוסי", "הגלילי"]) else
  false

theorem kindsOfSanctity  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 2).take 8 = ["פרה", "שילדה", "מין", "חמור", "ויש", "בו", "מקצת", "סימנין"] ∧
     (words.drop 25).take 4 = ["דהא", "טהורה", "והא", "טהורה"] ∧
     (words.drop 40).take 6 = ["הא", "קדושת", "הגוף", "והא", "קדושת", "דמים"]) ∧
    (((context6ap9.drop 2).take 6 = ["דהא", "קדושת", "דמים", "והא", "קדושת", "הגוף"]) ∧ (clean .goat = clean .sheep ∧ clean .cow ≠ clean .donkey ∧ firstborn .cow = true ∧ firstborn .donkey = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem ladder  :
    ((words.drop 63).take 5 = ["חמור", "שילדה", "מין", "סוס", "מהו"] ∧
     (words.drop 90).take 5 = ["פרה", "שילדה", "מין", "סוס", "מהו"]) ∧
    (bridge .cow .donkey = true ∧ bridge .donkey .horse = true ∧ bridge .cow .horse = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem restrictedReading (m : Bool) :
    ((words.drop 133).take 7 = ["מאי", "לאו", "אפי'", "פרה", "שילדה", "מין", "סוס"] ∧
     (words.drop 164).take 3 = ["מאי", "לאו", "אתרוייהו"]) ∧
    (narrow .cow .donkey m = m ∧ narrow .donkey .horse m = false ∧ narrow .cow .horse m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem apparentSimilarity  :
    ((words.drop 177).take 4 = ["למאי", "קתני", "לה", "לפטורא"] ∧
     (words.drop 211).take 5 = ["התם", "הוא", "דיש", "לה", "קרנים"] ∧
     (words.drop 233).take 4 = ["אידי", "ואידי", "פרסותיה", "קלוטות"]) ∧
    (horns .cow ≠ horns .donkey ∧ splitHoof .cow ≠ splitHoof .donkey ∧ horns .donkey = horns .horse ∧ splitHoof .donkey = splitHoof .horse ∧ narrow .donkey .horse false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem mother  :
    ((words.drop 244).take 3 = ["ומה", "הן", "באכילה"] ∧
     (words.drop 271).take 4 = ["אלא", "זיל", "בתר", "אימיה"]) ∧
    (allowed .cow .donkey = true ∧ allowed .donkey .cow = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem source  :
    ((words.drop 303).take 4 = ["טהור", "שנולד", "מן", "הטמא"] ∧
     (words.drop 307).take 7 = ["או", "אינו", "אלא", "טמא", "הנולד", "מן", "הטהור"]) ∧
    (((context6bp1.drop 17).take 10 = ["הוא", "טמא", "ואין", "טמא", "הנולד", "מן", "הטהור", "טמא", "אלא", "טהור"]) ∧ (clean .goat = true ∧ allowed .donkey .goat = false ∧ allowed .goat .donkey = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MarksAcrossSpecies
