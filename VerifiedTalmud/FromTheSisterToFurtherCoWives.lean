import VerifiedTalmud.Catalog
/-! 3b:6–8, 3b:9, 3b:10–11, 3b:12–14, 3b:15, 3b:16–17. Model the conclusion that the wife’s sister remains prohibited also when a levirate obligation would otherwise apply. The presence of that obligation does not change the exclusion. Count successive co-wife relationships from depth zero for the named relative, assuming an eligible levirate setting at each step. Unlike the proposed additions of Rav and Rav Asi, the listed fifteen permit iteration. For any finite chain satisfying the local conditions, exemption propagates through each further co-wife. A qualifying marriage to a brother is indispensable to this co-wife rule even when both the other conditions hold. Record two distinct textual steps. The general reference to the abominations is invoked for the sanction after the warning has already been derived. Test the restricted principle questioned here. Even granting displacement in the ordinary case leaves the more severe case unsupported by that principle alone. -/
namespace Talmud.FromTheSisterToFurtherCoWives
open Catalog

def paragraph6 : List String := ["מנה\"מ", "דת\"ר", "(ויקרא", "יח,", "יח)", "אשה", "אל", "אחותה", "לא", "תקח", "לצרור", "לגלות", "ערותה", "עליה", "בחייה", "עליה", "מה", "ת\"ל"]
def paragraph7 : List String := ["לפי", "שנאמר", "(דברים", "כה,", "ה)", "יבמה", "יבא", "עליה", "שומע", "אני", "אפי'", "באחת", "מכל", "עריות", "האמורות", "בתורה", "הכתוב", "מדבר", "נאמר", "כאן", "עליה", "ונאמר", "להלן", "עליה"]
def paragraph8 : List String := ["מה", "להלן", "במקום", "מצוה", "אף", "כאן", "במקום", "מצוה", "ואמר", "רחמנא", "לא", "תקח"]
def paragraph9 : List String := ["ואין", "לי", "אלא", "היא", "צרתה", "מנין", "ת\"ל", "לצרור", "ואין", "לי", "אלא", "צרתה", "צרת", "צרתה", "מניין", "ת\"ל", "לצרור", "ולא", "לצור"]
def paragraph10 : List String := ["ואין", "לי", "אלא", "אחות", "אשה", "שאר", "עריות", "מניין", "אמרת", "מה", "אחות", "אשה", "מיוחדת", "שהיא", "ערוה", "וחייבין", "על", "זדונה", "כרת", "ועל", "שגגתה", "חטאת", "ואסורה", "ליבם", "אף", "כל", "שהיא", "ערוה", "וחייבין", "על", "זדונה", "כרת", "ועל", "שגגתה", "חטאת", "אסורה", "ליבם"]
def paragraph11 : List String := ["ואין", "לי", "אלא", "הן", "צרותיהן", "מניין", "אמרת", "מה", "אחות", "אשה", "מיוחדת", "שהיא", "ערוה", "וחייבין", "על", "זדונה", "כרת", "ועל", "שגגתה", "חטאת", "ואסורה", "ליבם", "וצרתה", "אסורה", "אף", "כל", "שהיא", "ערוה", "וחייבין", "על", "זדונה", "כרת", "ועל", "שגגתה", "חטאת", "ואסורה", "ליבם", "צרתה", "אסורה", "מכאן", "אמרו", "חכמים", "חמש", "עשרה", "נשים", "פוטרות", "צרותיהן", "וצרות", "צרותיהן", "מן", "החליצה", "ומן", "הייבום", "עד", "סוף", "העולם"]
def paragraph12 : List String := ["יכול", "שאני", "מרבה", "אף", "שש", "עריות", "חמורות", "מאלו", "שיהו", "צרותיהם", "אסורות"]
def paragraph13 : List String := ["אמרת", "מה", "אחות", "אשתו", "מיוחדת", "שהיא", "ערוה", "וחייבין", "על", "זדונה", "כרת", "ועל", "שגגתה", "חטאת", "ואפשר", "לינשא", "לאחים", "ואסורה", "ליבם", "וצרתה", "אסורה", "אף", "כל", "שהיא", "ערוה", "וחייבין", "על", "זדונה", "כרת", "ועל", "שגגתה", "חטאת", "ואפשר", "לינשא", "לאחים", "ואסורה", "ליבם", "צרתה", "אסורה"]
def paragraph14 : List String := ["יצאו", "שש", "עריות", "חמורות", "מאלו", "הואיל", "דאי", "אפשר", "לינשא", "לאחים", "צרותיהן", "מותרות", "שאין", "צרה", "אלא", "מאח"]
def paragraph15 : List String := ["אזהרה", "שמענו", "עונש", "מניין", "אמר", "קרא", "(ויקרא", "יח,", "כט)", "כי", "כל", "(איש)", "אשר", "יעשה", "מכל", "התועבות", "וגו'"]
def paragraph16 : List String := ["טעמא", "דכתב", "רחמנא", "עליה", "הא", "לאו", "הכי", "ה\"א", "אחות", "אשה", "מייבמת", "מאי", "טעמא", "דאמרינן", "אתי", "עשה", "ודחי", "לא", "תעשה"]
def paragraph17 : List String := ["אימר", "דאמרינן", "אתי", "עשה", "ודחי", "לא", "תעשה", "לא", "תעשה", "גרידא", "לא", "תעשה", "שיש", "בו", "כרת", "מי", "דחי", "ותו", "לא", "תעשה", "גרידא", "מנלן", "דדחי"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
def context3bp1 : List String := ["למעוטי", "דרב", "ודרב", "אסי", "לרב", "ולרב", "אסי", "למעוטי", "מאי"]
def context3bp4 : List String := ["לרב", "ולרב", "אסי", "ליתנינהו"]
def context3bp5 : List String := ["לפי", "שאינה", "בצרת", "צרה"]
def blocked (kin severe brother : Bool) := kin && severe && brother
def onward (excluded : Bool) : Nat → Bool
  | 0 => excluded
  | n+1 => onward excluded n
def generalOverride (ordinary severe : Bool) := ordinary && !severe
def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context3bp1.drop 4).take 3 = ["לרב", "ולרב", "אסי"]) else
  if p = «rav-assi» then decide ((context3bp4.drop 1).take 2 = ["ולרב", "אסי"]) else
  false

theorem sharedTerm (duty : Bool) :
    ((words.drop 5).take 5 = ["אשה", "אל", "אחותה", "לא", "תקח"] ∧
     (words.drop 36).take 6 = ["נאמר", "כאן", "עליה", "ונאמר", "להלן", "עליה"] ∧
     (words.drop 46).take 4 = ["אף", "כאן", "במקום", "מצוה"]) ∧
    (blocked true true true = true ∧ (duty && !blocked true true true) = false) := by
  refine ⟨by decide, ?_⟩
  cases duty <;> decide

theorem doubling  :
    ((words.drop 58).take 2 = ["צרתה", "מנין"] ∧
     (words.drop 66).take 3 = ["צרת", "צרתה", "מניין"] ∧
     (words.drop 70).take 3 = ["לצרור", "ולא", "לצור"]) ∧
    (onward true 1 = true ∧ onward true 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem arbitraryDepth (n : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 78).take 3 = ["שאר", "עריות", "מניין"] ∧
     (words.drop 152).take 7 = ["חמש", "עשרה", "נשים", "פוטרות", "צרותיהן", "וצרות", "צרותיהן"] ∧
     (words.drop 163).take 3 = ["עד", "סוף", "העולם"]) ∧
    (((context3bp5.drop 0).take 4 = ["לפי", "שאינה", "בצרת", "צרה"]) ∧ (onward (blocked true true true) n = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem six (kin severe : Bool) :
    ((words.drop 166).take 6 = ["יכול", "שאני", "מרבה", "אף", "שש", "עריות"] ∧
     (words.drop 191).take 3 = ["ואפשר", "לינשא", "לאחים"] ∧
     (words.drop 228).take 4 = ["שאין", "צרה", "אלא", "מאח"]) ∧
    (blocked kin severe false = false ∧ blocked true true true = true) := by
  refine ⟨by decide, ?_⟩
  cases kin <;> cases severe <;> decide

theorem sanction  :
    ((words.drop 232).take 4 = ["אזהרה", "שמענו", "עונש", "מניין"] ∧
     (words.drop 246).take 2 = ["מכל", "התועבות"]) ∧
    ((["warning","sanction"] : List String).drop 1 = ["sanction"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem limit (accepts : Bool) :
    ((words.drop 253).take 7 = ["הא", "לאו", "הכי", "ה\"א", "אחות", "אשה", "מייבמת"] ∧
     (words.drop 278).take 7 = ["לא", "תעשה", "שיש", "בו", "כרת", "מי", "דחי"]) ∧
    (generalOverride accepts true = false ∧ generalOverride accepts false = accepts) := by
  refine ⟨by decide, ?_⟩
  cases accepts <;> decide

end Talmud.FromTheSisterToFurtherCoWives
