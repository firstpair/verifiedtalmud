import VerifiedTalmud.Catalog
/-! 41a:10, 41a:11, 41a:12. Under Rabbi Ḥanan’s reading, fix the time to eat the stated wheat portion while reclining with relish. The entrant is impure at once. Worn articles differ from carried ones exactly before that duration has elapsed. Take a fragment meeting this barley-size rule alone. Either contact or carrying suffices, and a shared roof cannot substitute for either. Rav Yosef or alternatively Rabbi Yitzḥak treats verse order as precedence. Track instead Rabbi Ḥanan’s measures. Following the two grains come the nazirite’s wine, the dried fig for carrying, and the pomegranate opening in a household vessel completed across the page. -/
namespace Talmud.FiveMeasuresInTheVerse
open Catalog

def paragraph10 : List String := ["חטה", "דתנן", "הנכנס", "לבית", "המנוגע", "וכליו", "על", "כתפיו", "וסנדליו", "וטבעותיו", "בידיו", "הוא", "והן", "טמאין", "מיד", "היה", "לבוש", "כליו", "וסנדליו", "ברגליו", "וטבעותיו", "באצבעותיו", "הוא", "טמא", "מיד", "והן", "טהורין", "עד", "שישהא", "בכדי", "אכילת", "פרס", "פת", "חטין", "ולא", "פת", "שעורין", "מיסב", "ואוכלן", "בלפתן"]
def paragraph11 : List String := ["שעורה", "דתנן", "עצם", "כשעורה", "מטמא", "במגע", "ובמשא", "ואינו", "מטמא", "באהל"]
def paragraph12 : List String := ["גפן", "כדי", "רביעית", "יין", "לנזיר", "תאנה", "כגרוגרת", "להוצאת", "שבת", "רמון", "כדתנן", "כל", "כלי", "בעלי", "בתים"]
def context41ap9 : List String := ["ופליגא", "דרבי", "חנן", "דא\"ר", "חנן", "כל", "הפסוק", "כולו", "לשיעורין", "נאמר"]
def context41ap8 : List String := ["דאמר", "רב", "יוסף", "ואיתימא", "רבי", "יצחק", "כל", "המוקדם", "בפסוק", "זה", "מוקדם", "לברכה", "שנאמר", "(דברים", "ח,", "ח)", "ארץ", "חטה", "ושעורה", "וגפן", "ותאנה", "ורמון", "ארץ", "זית", "שמן", "ודבש"]
def context41bp1 : List String := ["שיעורן", "כרמונים"]
def words : List String := paragraph10 ++ paragraph11 ++ paragraph12

def tainted (worn : Bool) (elapsed meal : Nat) : Prop := worn = false ∨ meal ≤ elapsed
def bone (enough touch carry _roof : Bool) := enough && (touch || carry)
inductive Scale where
  | meal | grain | wine | driedFig | opening
  deriving DecidableEq
open Scale
def indexed := [meal, grain, wine, driedFig, opening]

def inPassage (p : Person) : Bool :=
  if p = «rebbi-hanan» then decide ((context41ap9.drop 1).take 2 = ["דרבי", "חנן"]) else
  if p = «rav-yosef-b-chiyya» then decide ((context41ap8.drop 1).take 2 = ["רב", "יוסף"]) else
  if p = «rabbi-yitzhak» then decide ((context41ap8.drop 4).take 2 = ["רבי", "יצחק"]) else
  false

theorem wheat (t m : Nat) :
    (inPassage «rebbi-hanan» = true ∧
     (words.drop 32).take 5 = ["פת", "חטין", "ולא", "פת", "שעורין"]) ∧
    ((tainted false t m ∧ ¬tainted true t m) ↔ t < m) := by
  refine ⟨by decide, ?_⟩
  simp [tainted]

theorem barley (a b roof : Bool) :
    (inPassage «rebbi-hanan» = true ∧
     (words.drop 42).take 8 = ["עצם", "כשעורה", "מטמא", "במגע", "ובמשא", "ואינו", "מטמא", "באהל"]) ∧
    (bone true a b roof = bone true a b false ∧ (bone true a b roof = false ↔ a = false ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases roof <;> decide

theorem threeMore :
    (inPassage «rebbi-hanan» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (context41bp1.drop 0).take 2 = ["שיעורן", "כרמונים"] ∧
     (words.drop 50).take 15 = ["גפן", "כדי", "רביעית", "יין", "לנזיר", "תאנה", "כגרוגרת", "להוצאת", "שבת", "רמון", "כדתנן", "כל", "כלי", "בעלי", "בתים"]) ∧
    (indexed.Nodup ∧ indexed.take 2 = [meal, grain] ∧ indexed.drop 2 = [wine, driedFig, opening]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FiveMeasuresInTheVerse
