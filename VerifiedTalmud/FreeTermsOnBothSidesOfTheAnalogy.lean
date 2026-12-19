import VerifiedTalmud.Catalog
/-! 64a:16–19. The juxtaposition with seminal emission and the mention there of garment and hide free the terms on the creeping-animal side. With only this redundancy, immunity to rebuttal depends on the one-sided rule. Given the first redundancy, freeing the corpse-side words through the same route makes the analogy secure even under the stricter policy. -/
namespace Talmud.FreeTermsOnBothSidesOfTheAnalogy
open Catalog

def paragraph16 : List String := ["ומופנה", "דאי", "לאו", "מופנה", "איכא", "למיפרך", "מה", "לשרץ", "שכן", "מטמא", "בכעדשה"]
def paragraph17 : List String := ["לאי", "אפנויי", "מופני)", "מכדי", "שרץ", "איתקש", "לשכבת", "זרע", "דכתיב", "(ויקרא", "כב,", "ד)", "איש", "אשר", "תצא", "ממנו", "שכבת", "זרע", "וסמיך", "ליה", "איש", "אשר", "יגע", "בכל", "שרץ", "וכתיב", "ביה", "בשכבת", "זרע", "וכל", "בגד", "וכל", "עור", "אשר", "יהיה", "עליו", "שכבת", "זרע", "בגד", "ועור", "דכתב", "רחמנא", "בשרץ", "למה", "לי", "שמע", "מינה", "לאפנויי"]
def paragraph18 : List String := ["ואכתי", "מופנה", "מצד", "אחד", "הוא", "הניחא", "למאן", "דאמר", "מופנה", "מצד", "אחד", "למידין", "ואין", "משיבין", "אלא", "למאן", "דאמר", "למידין", "ומשיבין", "מאי", "איכא", "למימר"]
def paragraph19 : List String := ["דמת", "נמי", "אפנויי", "מופנה", "מכדי", "מת", "אתקש", "לשכבת", "זרע", "דכתיב", "(ויקרא", "כב,", "ד)", "והנוגע", "בכל", "טמא", "נפש", "או", "איש", "אשר", "תצא", "ממנו", "שכבת", "זרע", "וכתיב", "בשכבת", "זרע", "וכל", "בגד", "וכל", "עור", "בגד", "ועור", "דכתב", "רחמנא", "במת", "למה", "לי", "ש\"מ", "לאפנויי:"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19
def spare (linked garmentAndHide : Bool) := linked && garmentAndHide
def protectedRule (oneEnough creeping corpse : Bool) :=
  (creeping && corpse) || (oneEnough && (creeping || corpse))

theorem textualCase (one link : Bool) :
    ((words.drop 6).take 5 = ["מה", "לשרץ", "שכן", "מטמא", "בכעדשה"] ∧
     (words.drop 15).take 4 = ["שרץ", "איתקש", "לשכבת", "זרע"] ∧
     (words.drop 40).take 4 = ["וכל", "בגד", "וכל", "עור"] ∧
     (words.drop 49).take 10 = ["בגד", "ועור", "דכתב", "רחמנא", "בשרץ", "למה", "לי", "שמע", "מינה", "לאפנויי"]) ∧
    (protectedRule one (spare link true) false = true ↔ one = true ∧ link = true) := by
  refine ⟨by decide, ?_⟩
  cases one <;> cases link <;> decide

theorem consequence (link terms : Bool) :
    ((words.drop 59).take 5 = ["ואכתי", "מופנה", "מצד", "אחד", "הוא"] ∧
     (words.drop 76).take 5 = ["למידין", "ומשיבין", "מאי", "איכא", "למימר"] ∧
     (words.drop 81).take 4 = ["דמת", "נמי", "אפנויי", "מופנה"] ∧
     (words.drop 112).take 9 = ["בגד", "ועור", "דכתב", "רחמנא", "במת", "למה", "לי", "ש\"מ", "לאפנויי:"]) ∧
    ((protectedRule false true (spare link terms) = protectedRule true true (spare link terms)) ↔ link = true ∧ terms = true) := by
  refine ⟨by decide, ?_⟩
  cases link <;> cases terms <;> decide

end Talmud.FreeTermsOnBothSidesOfTheAnalogy
