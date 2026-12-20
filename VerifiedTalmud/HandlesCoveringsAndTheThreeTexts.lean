import VerifiedTalmud.Catalog
import VerifiedTalmud.ExclusionsAndTheHandleOfAHide
/-! 118a:5–6, 118a:7–10, 118a:11–12, 118a:13–15, 118a:16–19, 118a:20–21, 118a:24–25, 118a:26–27, 118a:28–29. The three coordinates encode receiving, imparting and contributing to the food amount. A handle alone suffices for the first two. A covering has all three even if it is unsuitable as a handle. Project away the contribution to quantity. The first two coordinates already follow for a covering and exactly the last one distinguishes a covering from an unprotective handle. Model the stated direction as a necessary implication for a handle. It excludes receiving alone while leaving imparting alone logically possible. The extra occurrence begins a search for the supporting source. Use the next page’s explicit reading for entry. Under the preceding implication, requiring entry is equivalent to requiring both effects. Label the cited differentiators in order, namely multiplicity of susceptible foods, the oven’s airspace, and the carcass’s own impurity with transmission to people. In the one-precedent argument all three objections are distinct. Rav Huna son of Rav Yehoshua compares unprepared fruit to an unfinished oven. Omit readiness from the test and use the revised ground instead. Both remaining sources can transmit without the specified direct touch while seeds cannot. Seeds and a carcass are food, defeating their use to derive the oven. Together with the preceding test of seeds this leaves the carcass as the initial candidate. The next objection concerns the strength of that derivation. Both proposed sources lack the ability to transmit to people in the comparison. The direct carcass text adds exactly that target beyond the restricted inference. In the earlier exposition by Rava or an anonymous teacher, the covering conveys contact but contributes no mass to the severe threshold. Reuse the preceding measurement model. When meat alone is short, no amount of that hide can cure the deficiency. The passage proposes redirecting the text supporting contact. -/
namespace Talmud.HandlesCoveringsAndTheThreeTexts
open Catalog

set_option maxRecDepth 4096

def paragraph5 : List String := ["תנן", "התם", "כל", "שהוא", "יד", "ולא", "שומר", "טמא", "ומטמא", "ואינו", "מצטרף"]
def paragraph6 : List String := ["שומר", "ואע\"פ", "שאינו", "יד", "טמא", "ומטמא", "ומצטרף", "לא", "יד", "ולא", "שומר", "לא", "טמא", "ולא", "מטמא"]
def paragraph7 : List String := ["ידות", "היכא", "כתיבי", "דכתיב", "(ויקרא", "יא,", "לח)", "וכי", "יותן", "מים", "על", "זרע", "ונפל", "מנבלתם", "עליו", "טמא", "הוא", "לכם", "לכם", "לכל", "שבצרכיכם", "לרבות", "את", "הידות"]
def paragraph8 : List String := ["וכתיב", "(ויקרא", "יא,", "לט)", "וכי", "ימות", "מן", "הבהמה", "אשר", "היא", "לכם", "לכם", "לכל", "שבצרכיכם", "לרבות", "את", "הידות", "יד", "להכניס", "ולהוציא"]
def paragraph9 : List String := ["שומר", "להכניס", "ולהוציא", "לא", "צריך", "קרא", "ק\"ו", "מיד", "אתי", "ומה", "יד", "שאינה", "מגינה", "מכנסת", "ומוציאה", "שומר", "לא", "כ\"ש"]
def paragraph10 : List String := ["שומר", "דכתב", "רחמנא", "למה", "לי", "ש\"מ", "לצרף"]
def paragraph11 : List String := ["ואימא", "יד", "להכניס", "ולא", "להוציא", "שומר", "להכניס", "ולהוציא", "אבל", "יד", "להוציא", "ושומר", "לצרף", "לא"]
def paragraph12 : List String := ["יד", "להכניס", "ולא", "להוציא", "לא", "מצית", "אמרת", "השתא", "עיולי", "מעיילא", "אפוקי", "מיבעיא"]
def paragraph13 : List String := ["ואימא", "יד", "להוציא", "ולא", "להכניס", "שומר", "להוציא", "ולהכניס", "אבל", "יד", "להכניס", "ושומר", "לצרף", "לא"]
def paragraph14 : List String := ["יד", "יתירא", "כתיב", "(ויקרא", "יא,", "לה)", "תנור", "וכירים", "יותץ", "וגו'"]
def paragraph15 : List String := ["לכם", "לכל", "שבצרכיכם", "לרבות", "את", "הידות"]
def paragraph16 : List String := ["הי", "מינייהו", "מייתר"]
def paragraph17 : List String := ["לכתוב", "רחמנא", "בזרעים", "וליתו", "הנך", "מינייהו", "מה", "לזרעים", "שכן", "טומאתן", "מרובה"]
def paragraph18 : List String := ["לכתוב", "רחמנא", "בתנור", "וליתי", "הנך", "מיניה", "מה", "לתנור", "שכן", "מטמא", "מאוירו"]
def paragraph19 : List String := ["לכתוב", "רחמנא", "בנבלה", "וליתי", "הנך", "מינה", "מה", "לנבלה", "שכן", "מטמאה", "אדם", "ומטמאה", "במשא", "וטומאה", "יוצאה", "מגופה"]
def paragraph20 : List String := ["חדא", "מחדא", "לא", "אתיא", "תיתי", "חדא", "מתרתי"]
def paragraph21 : List String := ["הי", "תיתי", "לא", "לכתוב", "רחמנא", "בזרעים", "ותיתי", "מהנך", "מה", "להנך", "שכן", "מטמאין", "שלא", "בהכשר", "תאמר", "בזרעים", "שאין", "מטמאין", "אלא", "בהכשר"]
def paragraph24 : List String := ["לא", "לכתוב", "רחמנא", "בתנור", "ותיתי", "מהנך", "מה", "להנך", "שכן", "אוכל"]
def paragraph25 : List String := ["לא", "לכתוב", "רחמנא", "בנבלה", "ותיתי", "מהנך", "(אין", "הכי", "נמי", "אלא)", "יד", "דנבלה", "למה", "לי", "אם", "אינו", "ענין", "ליד", "נבלה", "תנהו", "ענין", "ליד", "דעלמא"]
def paragraph26 : List String := ["יד", "להכניס", "יד", "להוציא", "שומר", "לצרף"]
def paragraph27 : List String := ["ואכתי", "יד", "דנבלה", "אצטריך", "דאי", "לא", "כתב", "רחמנא", "בנבלה", "הוה", "אמינא", "דיו", "לבא", "מן", "הדין", "להיות", "כנדון", "מה", "הנך", "לא", "מטמא", "אדם", "אף", "נבלה", "לא", "מטמאה", "אדם"]
def paragraph28 : List String := ["אלא", "יד", "דנבלה", "מיצרך", "צריך", "ושומר", "דנבלה", "הוא", "דלא", "צריך", "למאי", "הלכתא", "כתביה", "רחמנא", "אי", "לאיצטרופי", "אמרת", "לא", "מצטרף", "ולהוציא", "קל", "וחומר", "מיד", "אתי"]
def paragraph29 : List String := ["אלא", "אם", "אין", "ענין", "לשומר", "דנבלה", "תנהו", "ענין", "ליד", "דנבלה", "ואם", "אינו", "ענין", "ליד", "דנבלה", "תנהו", "ענין", "ליד", "דעלמא", "יד", "להוציא", "יד", "להכניס", "ושומר", "לצרף"]
def context118ap22 : List String := ["אמר", "רב", "הונא", "בריה", "דרב", "יהושע", "פירות", "שלא", "הוכשרו", "כתנור", "שלא", "נגמרה", "מלאכתו", "דמי"]
def context118ap2 : List String := ["מאי", "קאמר", "אמר", "רבא", "ואמרי", "לה", "כדי", "חסורי", "מיחסרא", "והכי", "קתני", "בנבלתה", "ולא", "בעור", "שאין", "עליו", "כזית", "בשר", "ועור", "משלימו", "לכזית"]
def context118ap23 : List String := ["אלא", "פריך", "הכי", "מה", "להנך", "שכן", "מטמאין", "שלא", "בנגיעה", "תאמר", "בזרעים", "שאין", "מטמאין", "אלא", "בנגיעה"]
def context118ap4 : List String := ["תלמוד", "לומר", "יטמא"]
def context118bp2 : List String := ["אלא", "מעיקרא", "כי", "כתיבא", "יד", "אהכנסה", "כתיבא"]
def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph21 ++ paragraph24 ++ paragraph25 ++ paragraph26 ++ paragraph27 ++ paragraph28 ++ paragraph29

inductive Source where
  | seeds | oven | carcass
  deriving DecidableEq
open Source
def effects (handle shield : Bool) := (handle || shield, handle || shield, shield)
def consistent (incoming outgoing : Bool) := !incoming || outgoing
def characteristic : Source → Nat
  | .seeds => 0
  | .oven => 1
  | .carcass => 2
def withoutContact (s : Source) := s != seeds
def food (s : Source) := s != oven
def objection (a b t : Source) :=
  (withoutContact a && withoutContact b && !withoutContact t) ||
  (food a && food b && !food t)
def extended (derived human : Bool) := !human || !derived

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((context118ap22.drop 1).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) else
  if p = «rava» then decide ((context118ap2.drop 2).take 2 = ["אמר", "רבא"]) else
  false

theorem effectsTable (h s : Bool) :
    ((words.drop 4).take 7 = ["יד", "ולא", "שומר", "טמא", "ומטמא", "ואינו", "מצטרף"] ∧
     (words.drop 11).take 7 = ["שומר", "ואע\"פ", "שאינו", "יד", "טמא", "ומטמא", "ומצטרף"]) ∧
    ((effects h s = (true,true,false) ↔ h = true ∧ s = false) ∧ (effects h s = (true,true,true) ↔ s = true) ∧ (effects h s = (false,false,false) ↔ h = false ∧ s = false)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases s <;> decide

theorem surplus (h : Bool) :
    ((words.drop 44).take 6 = ["לכם", "לכל", "שבצרכיכם", "לרבות", "את", "הידות"] ∧
     (words.drop 67).take 3 = ["יד", "להכניס", "ולהוציא"] ∧
     (words.drop 70).take 6 = ["שומר", "להכניס", "ולהוציא", "לא", "צריך", "קרא"] ∧
     (words.drop 93).take 2 = ["ש\"מ", "לצרף"]) ∧
    ((effects true false).1 = (effects h true).1 ∧ (effects true false).2.1 = (effects h true).2.1 ∧ (effects true false).2.2 ≠ (effects h true).2.2) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem asymmetry (i o : Bool) :
    ((words.drop 95).take 5 = ["ואימא", "יד", "להכניס", "ולא", "להוציא"] ∧
     (words.drop 116).take 5 = ["השתא", "עיולי", "מעיילא", "אפוקי", "מיבעיא"]) ∧
    ((consistent i o = false ↔ i = true ∧ o = false) ∧ consistent false true = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases o <;> decide

theorem extraText (i o : Bool) :
    ((context118bp2.drop 4).take 3 = ["יד", "אהכנסה", "כתיבא"] ∧
     (words.drop 121).take 5 = ["ואימא", "יד", "להוציא", "ולא", "להכניס"] ∧
     (words.drop 135).take 3 = ["יד", "יתירא", "כתיב"] ∧
     (words.drop 145).take 6 = ["לכם", "לכל", "שבצרכיכם", "לרבות", "את", "הידות"]) ∧
    ((consistent i o = true ∧ i = true) ↔ i = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases o <;> decide

theorem singlePrecedent (x y : Source) :
    ((words.drop 151).take 3 = ["הי", "מינייהו", "מייתר"] ∧
     (words.drop 160).take 5 = ["מה", "לזרעים", "שכן", "טומאתן", "מרובה"] ∧
     (words.drop 171).take 5 = ["מה", "לתנור", "שכן", "מטמא", "מאוירו"] ∧
     (words.drop 182).take 7 = ["מה", "לנבלה", "שכן", "מטמאה", "אדם", "ומטמאה", "במשא"]) ∧
    ((characteristic x = characteristic y ↔ x = y)) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

theorem seedsCase :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (context118ap23.drop 3).take 6 = ["מה", "להנך", "שכן", "מטמאין", "שלא", "בנגיעה"] ∧
     (words.drop 192).take 7 = ["חדא", "מחדא", "לא", "אתיא", "תיתי", "חדא", "מתרתי"] ∧
     (words.drop 213).take 6 = ["תאמר", "בזרעים", "שאין", "מטמאין", "אלא", "בהכשר"]) ∧
    (objection oven carcass seeds = true ∧ withoutContact seeds = false ∧ food oven = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem whichText :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (context118ap23.drop 3).take 6 = ["מה", "להנך", "שכן", "מטמאין", "שלא", "בנגיעה"] ∧
     (words.drop 225).take 4 = ["מה", "להנך", "שכן", "אוכל"] ∧
     (words.drop 229).take 6 = ["לא", "לכתוב", "רחמנא", "בנבלה", "ותיתי", "מהנך"]) ∧
    ([(seeds,oven,carcass),(oven,carcass,seeds),(carcass,seeds,oven)].filter (fun x => !(objection x.2.1 x.2.2 x.1)) = [(carcass,seeds,oven)]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem limit (human : Bool) :
    ((words.drop 252).take 6 = ["יד", "להכניס", "יד", "להוציא", "שומר", "לצרף"] ∧
     (words.drop 275).take 10 = ["מה", "הנך", "לא", "מטמא", "אדם", "אף", "נבלה", "לא", "מטמאה", "אדם"]) ∧
    (extended false human ≠ extended true human ↔ human = true) := by
  refine ⟨by decide, ?_⟩
  cases human <;> decide

theorem reassignment (meat hide minimum : Nat) :
    (inPassage «rava» = true ∧
     (context118ap4.drop 0).take 3 = ["תלמוד", "לומר", "יטמא"] ∧
     (words.drop 290).take 5 = ["ושומר", "דנבלה", "הוא", "דלא", "צריך"] ∧
     (words.drop 324).take 10 = ["תנהו", "ענין", "ליד", "דעלמא", "יד", "להוציא", "יד", "להכניס", "ושומר", "לצרף"]) ∧
    (meat < minimum → ¬ ExclusionsAndTheHandleOfAHide.threshold meat hide minimum false) := by
  refine ⟨by decide, ?_⟩
  simp [ExclusionsAndTheHandleOfAHide.threshold]

end Talmud.HandlesCoveringsAndTheThreeTexts
