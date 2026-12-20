import VerifiedTalmud.Catalog
/-! 109a:1–2, 109a:3–4, 109a:5–7, 109a:8–9, 109a:10–11, 109a:12, 109a:13. Assume the required quantity is present and the defect arose in sanctity precisely in the cases here retained on the altar. Test the effect of widening the class beyond fit offerings. Represent the handful, frankincense, incense, specified meal offerings and libations as the third group at their requisite measures. The first two flags denote the burnt offering and the listed sacrificial portions. Use one of the listed post-consecration defects. When retention on the altar is granted, the underlying animal class still determines whether the test applies. Encode an olive-bulk and its parts in a common subdivision. Burnt-offering flesh is destined for the altar and can complete its portions. For peace offerings only the sacrificial portions are destined for the altar. The cited general combination rules for eating piggul and notar reach beyond the wholly burned class. Model that contrast for these two named rules. In the peace-offering example, the intended acts of eating flesh and burning portions differ. Two parts each smaller than the unit therefore need not combine for intent even if eating forbidden material would reach the unit. Use the threshold introduced in Rabbi Yehoshua’s teaching for flesh or portions surviving before sprinkling. With exactly a unit remaining across two positive parts, the combined eating measure and the separate thresholds diverge. -/
namespace Talmud.CombiningFleshAndPortions
open Catalog

def paragraph1 : List String := ["מתני׳", "אחד", "קדשים", "כשרין", "ואחד", "קדשים", "פסולין", "שהיה", "פסולן", "בקודש", "והקריבן", "בחוץ", "חייב"]
def paragraph2 : List String := ["המעלה", "כזית", "מן", "העולה", "ומן", "האימורין", "בחוץ", "חייב:"]
def paragraph3 : List String := ["גמ׳", "ת\"ר", "(ויקרא", "יז,", "ח)", "אשר", "יעלה", "עולה", "או", "זבח", "אין", "לי", "אלא", "עולה", "מנין", "לרבות", "אימורי", "אשם", "ואימורי", "חטאת", "ואימורי", "קדשי", "קדשים", "ואימורי", "קדשים", "קלים", "ת\"ל", "זבח"]
def paragraph4 : List String := ["מנין", "לרבות", "הקומץ", "והלבונה", "והקטורת", "ומנחת", "כהנים", "ומנחת", "כהן", "משיח", "והמנסך", "שלשת", "לוגין", "יין", "ושלשת", "לוגין", "מים", "ת\"ל", "(ויקרא", "יז,", "ט)", "ואל", "פתח", "אהל", "מועד", "לא", "יביאנו", "כל", "הבא", "לפתח", "אהל", "מועד", "חייבין", "עליו", "בחוץ"]
def paragraph5 : List String := ["ואין", "לי", "אלא", "קדשים", "כשרים", "מנין", "לרבות", "פסולין"]
def paragraph6 : List String := ["כגון", "הלן", "והיוצא", "והטמא", "ושנשחט", "חוץ", "לזמנו", "וחוץ", "למקומו", "ושקבלו", "פסולין", "וזרקו", "את", "דמו", "והניתנין", "למטה", "שנתנן", "למעלה", "והניתנין", "למעלה", "שנתנן", "למטה", "והניתנין", "בחוץ", "שנתנן", "בפנים", "והניתנין", "בפנים", "שנתנן", "בחוץ", "ופסח", "וחטאת", "שנתנן", "שלא", "לשמן"]
def paragraph7 : List String := ["מנין", "ת\"ל", "לא", "יביאנו", "לעשות", "כל", "המתקבל", "בפתח", "אהל", "מועד", "חייבין", "עליו", "בחוץ:"]
def paragraph8 : List String := ["המעלה", "כזית", "מן", "העולה", "כו':", "עולה", "ואימוריה", "אין", "שלמים", "ואימוריהן", "לא"]
def paragraph9 : List String := ["תנינא", "להא", "דת\"ר", "עולה", "ואימוריה", "מצטרפין", "לכזית", "להעלותן", "בחוץ", "ולחייב", "עליהן", "משום", "פיגול", "נותר", "וטמא"]
def paragraph10 : List String := ["בשלמא", "העלאת", "עולה", "דכליל", "אין", "שלמים", "לא", "אלא", "פיגול", "ונותר", "וטמא", "מ\"ט"]
def paragraph11 : List String := ["והא", "תנן", "כל", "הפגולין", "מצטרפין", "וכל", "הנותרין", "מצטרפין", "קשיא", "פיגול", "אפיגול", "קשיא", "נותר", "אנותר"]
def paragraph12 : List String := ["פיגול", "אפיגול", "לא", "קשיא", "כאן", "בפיגול", "כאן", "במחשבת", "פיגול"]
def paragraph13 : List String := ["נותר", "אנותר", "לא", "קשיא", "כאן", "בנותר", "כאן", "בשניתותרו", "עד", "שלא", "נזרק", "הדם"]
def context109ap14 : List String := ["ומני", "רבי", "יהושע", "היא", "דתניא", "ר'", "יהושע", "אומר", "כל", "הזבחים", "שבתורה", "שנשתייר", "בהן", "כזית", "בשר"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13

def within (fit inSanctity : Bool) := fit || inSanctity
def included (burnt sacrificial otherBrought : Bool) :=
  burnt || sacrificial || otherBrought
def enough (unit flesh parts : Nat) (combine : Bool) : Prop :=
  if combine then unit ≤ flesh + parts else unit ≤ flesh ∨ unit ≤ parts
def together (burnt consumption : Bool) := burnt || consumption

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((context109ap14.drop 1).take 3 = ["רבי", "יהושע", "היא"]) else
  false

theorem fitness (f s : Bool) :
    ((words.drop 7).take 6 = ["שהיה", "פסולן", "בקודש", "והקריבן", "בחוץ", "חייב"] ∧
     (words.drop 13).take 8 = ["המעלה", "כזית", "מן", "העולה", "ומן", "האימורין", "בחוץ", "חייב:"]) ∧
    (within f s ≠ f ↔ f = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> decide

theorem scopeOfTheList (b s a : Bool) :
    ((words.drop 35).take 6 = ["מנין", "לרבות", "אימורי", "אשם", "ואימורי", "חטאת"] ∧
     (words.drop 76).take 8 = ["כל", "הבא", "לפתח", "אהל", "מועד", "חייבין", "עליו", "בחוץ"]) ∧
    (included b s a ≠ (b || s) ↔ b = false ∧ s = false ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> cases a <;> decide

theorem acceptedAfterTheFact (b s : Bool) :
    ((words.drop 89).take 3 = ["מנין", "לרבות", "פסולין"] ∧
     (words.drop 106).take 4 = ["והניתנין", "למטה", "שנתנן", "למעלה"] ∧
     (words.drop 132).take 8 = ["כל", "המתקבל", "בפתח", "אהל", "מועד", "חייבין", "עליו", "בחוץ:"]) ∧
    ((included b s false && within false true) = (b || s)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> decide

theorem splitMeasure (u f p : Nat) :
    ((words.drop 145).take 6 = ["עולה", "ואימוריה", "אין", "שלמים", "ואימוריהן", "לא"] ∧
     (words.drop 154).take 6 = ["עולה", "ואימוריה", "מצטרפין", "לכזית", "להעלותן", "בחוץ"]) ∧
    ((enough u f p true ∧ ¬ u ≤ p) ↔ p < u ∧ u ≤ f + p) := by
  refine ⟨by decide, ?_⟩
  simp [enough] <;> omega

theorem scopeOfObjection (b : Bool) :
    ((words.drop 173).take 5 = ["אלא", "פיגול", "ונותר", "וטמא", "מ\"ט"] ∧
     (words.drop 180).take 6 = ["כל", "הפגולין", "מצטרפין", "וכל", "הנותרין", "מצטרפין"]) ∧
    (together b true ≠ together b false ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem intentOrEating (u f p : Nat) :
    ((words.drop 196).take 5 = ["כאן", "בפיגול", "כאן", "במחשבת", "פיגול"]) ∧
    (f < u → p < u → u ≤ f + p → enough u f p true ∧ ¬ enough u f p false) := by
  refine ⟨by decide, ?_⟩
  simp [enough] <;> omega

theorem timeOfRemnant (f p u : Nat) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 205).take 8 = ["כאן", "בנותר", "כאן", "בשניתותרו", "עד", "שלא", "נזרק", "הדם"]) ∧
    (f + p = u → 0 < f → 0 < p → enough u f p true ∧ ¬ enough u f p false) := by
  refine ⟨by decide, ?_⟩
  simp [enough] <;> omega

end Talmud.CombiningFleshAndPortions
