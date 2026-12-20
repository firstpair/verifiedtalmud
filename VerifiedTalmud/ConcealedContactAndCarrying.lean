import VerifiedTalmud.Catalog
/-! 42b:8–9, 42b:11, 42b:19–20, 42b:23. Compare Abaye’s encapsulated reading with Rava’s concealed-place reading. Concealment already excludes direct bodily contact in this comparison. The distinction appears only for a source that transmits by carrying. For an example without the carrying route, test Abaye’s reply allowing either classification. Once the independent decree is supplied, both readings predict the same result. Take one olive-bulk as q positive units and measure total material in the same units. When the mode is otherwise valid, a portion and a supplement reach the common threshold exactly when the supplement fills the missing quantity. Rava treats the fold as barring bodily contact but not as a separate vessel within the oven. The creeping animal lacks the carrying route. The oven test instead uses entry into its airspace. -/
namespace Talmud.ConcealedContactAndCarrying
open Catalog

def paragraph8 : List String := ["איבעיא", "להו", "אותו", "מקום", "של", "אשה", "בלוע", "הוי", "או", "בית", "הסתרים", "הוי"]
def paragraph9 : List String := ["למאי", "נפקא", "מינה", "כגון", "שתחבה", "לה", "חבירתה", "כזית", "נבלה", "באותו", "מקום", "אי", "אמרת", "בלוע", "הוי", "טומאה", "בלועה", "לא", "מטמאה", "ואי", "אמרת", "בית", "הסתרים", "הוי", "נהי", "דבמגע", "לא", "מטמיא", "במשא", "מיהא", "מטמיא"]
def paragraph11 : List String := ["וטומאת", "בית", "הסתרים", "לא", "מטמאה", "אלא", "שגזרת", "הכתוב", "היא"]
def paragraph19 : List String := ["אם", "כן", "מה", "תלמוד", "לומר", "(ויקרא", "יא", ")", "והאוכל"]
def paragraph20 : List String := ["ליתן", "שיעור", "לנוגע", "ולנושא", "כאוכל", "מה", "אוכל", "בכזית", "אף", "נוגע", "ונושא", "בכזית"]
def paragraph23 : List String := ["שרץ", "בקומטו", "והכניסו", "לאויר", "התנור", "טמא", "פשיטא", "מהו", "דתימא", "תוכו", "אמר", "רחמנא"]
def context42bp10 : List String := ["אביי", "אמר", "בלוע", "הוי", "רבא", "אמר", "בית", "הסתרים", "הוי", "אמר", "רבא", "מנא", "אמינא", "לה", "דתניא", "אלא", "מפני", "שטומאת", "בית", "הסתרים", "היא"]
def context42bp12 : List String := ["ואביי", "חדא", "ועוד", "קאמר", "חדא", "דטומאה", "בלועה", "היא", "ועוד", "אפילו", "אם", "תמצי", "לומר", "טומאת", "בית", "הסתרים", "היא", "אינה", "מטמאה", "אלא", "שגזרת", "הכתוב", "היא"]
def context43ap1 : List String := ["ולא", "תוך", "תוכו", "קמ\"ל"]
def context42bp22 : List String := ["שרץ", "בקומטו", "טהור", "שרץ", "בנגיעה", "הוא", "דמטמא", "ובית", "הסתרים", "לאו", "בר", "מגע", "הוא", "נבלה", "בקומטו", "טמא", "נהי", "דבמגע", "לא", "מטמא", "במשא", "מיהא", "מטמא"]
def words : List String := paragraph8 ++ paragraph9 ++ paragraph11 ++ paragraph19 ++ paragraph20 ++ paragraph23

def bodyEffect (internalized canCarry bodilyContact : Bool) :=
  !internalized && (canCarry || bodilyContact)
def reachesOven (inside separatelyContained : Bool) := inside && !separatelyContained

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context42bp10.drop 0).take 2 = ["אביי", "אמר"]) else
  if p = «rava» then decide ((context42bp10.drop 4).take 2 = ["רבא", "אמר"]) else
  false

theorem difference (c : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 6).take 6 = ["בלוע", "הוי", "או", "בית", "הסתרים", "הוי"] ∧
     (words.drop 36).take 7 = ["נהי", "דבמגע", "לא", "מטמיא", "במשא", "מיהא", "מטמיא"]) ∧
    (bodyEffect true c false ≠ bodyEffect false c false ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem exception (i d : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (context42bp12.drop 8).take 9 = ["ועוד", "אפילו", "אם", "תמצי", "לומר", "טומאת", "בית", "הסתרים", "היא"] ∧
     (words.drop 43).take 9 = ["וטומאת", "בית", "הסתרים", "לא", "מטמאה", "אלא", "שגזרת", "הכתוב", "היא"]) ∧
    ((bodyEffect i false false || d) = d) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases d <;> decide

theorem measure (q a b : Nat) :
    ((words.drop 52).take 5 = ["אם", "כן", "מה", "תלמוד", "לומר"] ∧
     (words.drop 66).take 7 = ["מה", "אוכל", "בכזית", "אף", "נוגע", "ונושא", "בכזית"]) ∧
    (0 < q → (q ≤ a + b ↔ q-a ≤ b)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem airspace (i : Bool) :
    (inPassage «rava» = true ∧
     (context43ap1.drop 0).take 4 = ["ולא", "תוך", "תוכו", "קמ\"ל"] ∧
     (context42bp22.drop 3).take 4 = ["שרץ", "בנגיעה", "הוא", "דמטמא"] ∧
     (words.drop 73).take 6 = ["שרץ", "בקומטו", "והכניסו", "לאויר", "התנור", "טמא"]) ∧
    (bodyEffect false false false = false ∧ (reachesOven i false = true ↔ i = true)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.ConcealedContactAndCarrying
