import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 25b:7, 25b:8–9, 25b:10–11, 25b:12, 25b:14–15. Abaye’s mat argument faces different minimum quantities. Take the lentil threshold as smaller than the olive threshold without selecting units. At the lower boundary the sources differ. In Abaye’s reply to Rav Naḥman bar Zekharya, derivability through juxtaposition frees one occurrence for analogy. With exactly one side free, immunity from objection depends on the method. In the discussion between Ravina and Rav Aḥa of Difti, free wording on both sides supplies a common answer to both positions on one-sided analogies. Use one as a marker for a period ending at nightfall. Rava’s next verse sets a floor of seven days for the corpse case, even on the view importing both laws. Compare a positive even loss with the horn example of half payment. The field restriction leaves eating and trampling at zero in public despite the greater award in the injured party’s field. -/
namespace Talmud.TwoFreeTermsAndADomainLimit
open Catalog

def paragraph7 : List String := ["מופנה", "דאי", "לא", "מופנה", "איכא", "למפרך", "מה", "לשרץ", "שכן", "מטמא", "בכעדשה", "תאמר", "במת", "שאין", "מטמא", "בכעדשה", "אלא", "בכזית"]
def paragraph8 : List String := ["לאיי", "אפנויי", "מופנה", "מכדי", "שרץ", "אתקש", "לשכבת", "זרע", "דכתיב", "(ויקרא", "כב,", "ד)", "או", "איש", "אשר", "תצא", "וגו'", "וסמיך", "ליה", "או", "איש", "אשר", "יגע", "בכל", "שרץ", "וכתיב", "ביה", "בשכבת", "זרע", "(ויקרא", "טו,", "יז)", "וכל", "בגד", "וכל", "עור", "אשר", "יהיה", "עליו", "שכבת", "זרע"]
def paragraph9 : List String := ["בגד", "ועור", "דכתב", "רחמנא", "בשרץ", "למה", "לי", "ש\"מ", "לאפנויי"]
def paragraph10 : List String := ["ואכתי", "מופנה", "מצד", "אחד", "הוא", "הניחא", "למ\"ד", "מופנה", "מצד", "אחד", "למידין", "ואין", "משיבין", "שפיר", "אלא", "למ\"ד", "למידין", "ומשיבין", "מאי", "איכא", "למימר"]
def paragraph11 : List String := ["דמת", "נמי", "אפנויי", "מופנה", "מכדי", "מת", "אתקש", "לשכבת", "זרע", "דכתיב", "(ויקרא", "כב,", "ד)", "והנוגע", "בכל", "טמא", "נפש", "או", "איש", "אשר", "תצא", "ממנו", "וגו'", "וכתיב", "ביה", "בשכבת", "זרע", "וכל", "בגד", "וכל", "עור", "אשר", "יהיה", "עליו", "שכבת", "זרע", "בגד", "ועור", "דכתב", "רחמנא", "במת", "למה", "לי", "ש\"מ", "לאפנויי", "והוי", "מופנה", "משני", "צדדין"]
def paragraph12 : List String := ["הניחא", "למ\"ד", "דון", "מינה", "ואוקי", "באתרא", "אלא", "למ\"ד", "דון", "מינה", "ומינה", "מאי", "איכא", "למימר"]
def paragraph14 : List String := ["ותהא", "שן", "ורגל", "חייב", "ברשות", "הרבים", "מקל", "וחומר", "ומה", "קרן", "שברשות", "הניזק", "אינו", "משלם", "אלא", "חצי", "נזק", "ברשות", "הרבים", "חייבת", "שן", "ורגל", "שברשות", "הניזק", "משלם", "נזק", "שלם", "אינו", "דין", "שברה\"ר", "חייב"]
def paragraph15 : List String := ["אמר", "קרא", "(שמות", "כב,", "ד)", "ובער", "בשדה", "אחר", "ולא", "ברה\"ר"]
def context25bp5 : List String := ["א\"ל", "כבר", "רמא", "ניהליה", "ר\"נ", "בר", "זכריה", "לאביי", "וא\"ל", "אביי", "תנא", "ממפץ", "בשרץ", "מייתי", "לה", "וה\"ק", "מפץ", "בשרץ", "מניין", "ודין", "הוא", "ומה", "פכין", "קטנים", "שטהורים", "בזב", "טמאין", "בשרץ", "מפץ", "שטמא", "בזב", "אינו", "דין", "שיהא", "טמא", "בשרץ"]
def context25bp13 : List String := ["אמר", "רבא", "אמר", "קרא", "(במדבר", "לא,", "כד)", "וכבסתם", "בגדיכם", "ביום", "השביעי", "כל", "טמאות", "שאתם", "מטמאין", "במת", "לא", "יהו", "פחותין", "משבעה"]
def context25bp3 : List String := ["א\"ל", "רב", "אחא", "מדפתי", "לרבינא", "והא", "האי", "תנא", "לא", "דריש", "דיו", "ואע\"ג", "דלא", "מפריך", "ק\"ו", "דתניא", "מפץ", "במת", "מניין", "ודין", "הוא", "ומה", "פכין", "קטנים", "שטהורים", "בזב", "מטמא", "במת", "מפץ", "שמטמא", "בזב", "אינו", "דין", "שיטמא", "במת"]
def context25bp6 : List String := ["אלא", "מפץ", "במת", "מניין", "נאמר", "(ויקרא", "יא,", "לב)", "בגד", "ועור", "בשרץ", "ונאמר", "(במדבר", "לא,", "כ)", "בגד", "ועור", "במת", "מה", "בגד", "ועור", "האמור", "בשרץ", "מפץ", "טמא", "בו", "אף", "בגד", "ועור", "האמור", "במת", "מפץ", "טמא", "בו"]
def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph14 ++ paragraph15

def immune (a b allowOne : Bool) := (a && b) || (allowOne && (a || b))
def permits (amount threshold : Nat) := threshold ≤ amount
def duration (keepLocal : Bool) : Nat := max 7 (if keepLocal then 7 else 1)
def grazing (publicWay : Bool) (amount : Nat) := if publicWay then 0 else amount

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-zekharya» then decide ((context25bp5.drop 4).take 3 = ["ר\"נ", "בר", "זכריה"]) else
  if p = «abaye» then decide ((context25bp5.drop 8).take 2 = ["וא\"ל", "אביי"]) else
  if p = «rava» then decide ((context25bp13.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rav-aha-of-difti» then decide ((context25bp3.drop 1).take 3 = ["רב", "אחא", "מדפתי"]) else
  if p = «ravina-(i)» then decide ((context25bp3.drop 4).take 1 = ["לרבינא"]) else
  false

theorem scale (lentil olive : Nat) :
    (inPassage «abaye» = true ∧
     (context25bp6.drop 4).take 7 = ["נאמר", "(ויקרא", "יא,", "לב)", "בגד", "ועור", "בשרץ"] ∧
     (words.drop 6).take 5 = ["מה", "לשרץ", "שכן", "מטמא", "בכעדשה"] ∧
     (words.drop 13).take 5 = ["שאין", "מטמא", "בכעדשה", "אלא", "בכזית"]) ∧
    (lentil < olive → permits lentil lentil ∧ ¬ permits lentil olive) := by
  refine ⟨by decide, ?_⟩
  unfold permits
  omega

theorem firstSide (policy : Bool) :
    (inPassage «rav-nahman-b-zekharya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 22).take 4 = ["שרץ", "אתקש", "לשכבת", "זרע"] ∧
     (words.drop 59).take 9 = ["בגד", "ועור", "דכתב", "רחמנא", "בשרץ", "למה", "לי", "ש\"מ", "לאפנויי"]) ∧
    (immune true false policy = policy ∧ immune false false policy = false) := by
  refine ⟨by decide, ?_⟩
  cases policy <;> decide

theorem bothSides (policy : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-aha-of-difti» = true ∧
     (words.drop 83).take 3 = ["למ\"ד", "למידין", "ומשיבין"] ∧
     (words.drop 134).take 4 = ["והוי", "מופנה", "משני", "צדדין"]) ∧
    (immune true true policy = true ∧ (immune true false policy ≠ immune true true policy ↔ policy = false)) := by
  refine ⟨by decide, ?_⟩
  cases policy <;> decide

theorem durationFloor (localRule : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 140).take 9 = ["דון", "מינה", "ואוקי", "באתרא", "אלא", "למ\"ד", "דון", "מינה", "ומינה"]) ∧
    (duration localRule = 7) := by
  refine ⟨by decide, ?_⟩
  cases localRule <;> decide

theorem publicWay (half : Nat) :
    ((words.drop 152).take 8 = ["ותהא", "שן", "ורגל", "חייב", "ברשות", "הרבים", "מקל", "וחומר"] ∧
     (words.drop 188).take 5 = ["ובער", "בשדה", "אחר", "ולא", "ברה\"ר"]) ∧
    (0 < half → grazing true (2*half) < half ∧ half < grazing false (2*half)) := by
  refine ⟨by decide, ?_⟩
  simp [grazing] <;> omega

end Talmud.TwoFreeTermsAndADomainLimit
