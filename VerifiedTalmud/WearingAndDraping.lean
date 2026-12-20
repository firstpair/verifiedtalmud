import VerifiedTalmud.Catalog
/-! 4b:1–2, 4b:3, 4b:4, 4b:5. Treat an evident choice of placement and wording available for extra teaching as alternative grounds, as in the parallel analysis of the preceding example. Treat ordinary wearing as beneficial. For someone merely carrying garments, the joint rule differs from the unqualified draping rule precisely in the absence of benefit. With benefit present, an act of draping that is not wearing separates the rules. Assume the unqualified garment term already limits the materials to wool and linen. A second identical restriction then leaves every case unchanged. This is the proposed reading before further objections. -/
namespace Talmud.WearingAndDraping
open Catalog

def paragraph1 : List String := ["ש\"מ", "לאפנויי", "וגבי", "ציצית", "נמי", "איבעית", "אימא", "משום", "דמוכח", "ואיבעית", "אימא", "משום", "דמופנה"]
def paragraph2 : List String := ["איבעית", "אימא", "משום", "דמוכח", "דא\"כ", "לכתביה", "רחמנא", "גבי", "פרשת", "ציצית", "למאי", "הלכתא", "כתביה", "הכא", "ואיבעית", "אימא", "משום", "דמופנה", "מכדי", "כתב", "(ויקרא", "יט,", "יט)", "ובגד", "כלאים", "שעטנז", "לא", "יעלה", "עליך", "לא", "תלבש", "שעטנז", "ל\"ל", "ש\"מ", "לאפנויי"]
def paragraph3 : List String := ["הני", "מצרך", "צריכי", "דאי", "כתב", "רחמנא", "לא", "יעלה", "עליך", "הוה", "אמינא", "כל", "דרך", "העלאה", "אסר", "רחמנא", "ואפילו", "מוכרי", "כסות", "כתב", "רחמנא", "לא", "תלבש", "שעטנז", "דומיא", "דלבישה", "דאית", "ביה", "הנאה"]
def paragraph4 : List String := ["ואי", "כתב", "רחמנא", "לא", "תלבש", "ה\"א", "דוקא", "לבישה", "דנפיש", "הנייתה", "אבל", "העלאה", "לא", "כתב", "רחמנא", "לא", "יעלה", "עליך"]
def paragraph5 : List String := ["א\"כ", "לכתוב", "רחמנא", "לא", "תלבש", "שעטנז", "צמר", "ופשתים", "למה", "לי"]
def context4ap14 : List String := ["איבעית", "אימא", "משום", "דמוכח", "דאם", "כן", "לכתביה", "רחמנא", "גבי", "עריות", "ואיבעית", "אימא", "משום", "דמופני", "דאם", "כן", "לכתוב", "רחמנא", "לא", "יקח", "איש", "את", "אשת", "אביו", "לא", "יגלה", "כנף", "אביו", "למה", "לי"]
def context4bp6 : List String := ["מכדי", "כתב", "ובגד", "כלאים", "שעטנז", "לא", "יעלה", "עליך", "ותנא", "דבי", "רבי", "ישמעאל", "הואיל", "ונאמרו", "בתורה", "סתם", "בגדים", "ופרט", "לך", "הכתוב", "באחד", "מהן", "צמר", "ופשתים", "אף", "כל", "צמר", "ופשתים", "צמר", "ופשתים", "דכתב", "רחמנא", "ל\"ל", "ש\"מ", "לאפנויי"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5

def combined (wear drape benefit : Bool) := wear || (drape && benefit)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((context4bp6.drop 9).take 3 = ["דבי", "רבי", "ישמעאל"]) else
  false

theorem twoRoutes (placed free : Bool) :
    ((context4ap14.drop 24).take 6 = ["לא", "יגלה", "כנף", "אביו", "למה", "לי"] ∧
     (words.drop 0).take 2 = ["ש\"מ", "לאפנויי"] ∧
     (words.drop 23).take 4 = ["למאי", "הלכתא", "כתביה", "הכא"]) ∧
    ((placed || free) ≠ free ↔ placed = true ∧ free = false) := by
  refine ⟨by decide, ?_⟩
  cases placed <;> cases free <;> decide

theorem dealers (d b : Bool) :
    ((words.drop 64).take 3 = ["ואפילו", "מוכרי", "כסות"]) ∧
    (combined false d b ≠ d ↔ d = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases b <;> decide

theorem lesserBenefit (w d : Bool) :
    ((words.drop 83).take 4 = ["דוקא", "לבישה", "דנפיש", "הנייתה"]) ∧
    (combined w d true ≠ w ↔ d = true ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases d <;> decide

theorem materials (garment pair : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (context4bp6.drop 24).take 4 = ["אף", "כל", "צמר", "ופשתים"] ∧
     (words.drop 101).take 4 = ["צמר", "ופשתים", "למה", "לי"]) ∧
    (((garment && pair) && pair) = (garment && pair)) := by
  refine ⟨by decide, ?_⟩
  cases garment <;> cases pair <;> decide

end Talmud.WearingAndDraping
