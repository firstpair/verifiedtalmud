import VerifiedTalmud.Catalog
import VerifiedTalmud.TheSonAndTheOtherPerson
/-! 85b:10–12, 85b:13, 85b:22–23, 85b:24. Rabbi Yoshiya uses the repetition for personal scope. Rabbi Yonatan treats it as ordinary language, freeing a different phrase for the case after death. Exactly one inference consumes the Exodus verse on each reading. Transfer the condition on cursing to striking. Compare the resulting set with the proposal to include everyone in striking alone. Use the two binary classifications of the baraita. The general reference to the thief fills the sole uncovered pair. Fix the other prerequisites of this baraita and a covered victim. A relative counts as buyer but continuing possession still defeats completion. -/
namespace Talmud.TwoReadingsAndTheFourthCombination
open Catalog

def paragraph10 : List String := ["מנא", "ליה", "נפקא", "ליה", "מומקלל", "אביו", "ואמו", "מות", "יומת"]
def paragraph11 : List String := ["ואידך", "ההוא", "מיבעי", "ליה", "לרבות", "בת", "טומטום", "ואנדרוגינוס"]
def paragraph12 : List String := ["ותיפוק", "ליה", "מאיש", "איש", "דברה", "תורה", "כלשון", "בני", "אדם"]
def paragraph13 : List String := ["וליתני", "חומר", "במכה", "מבמקלל", "שהמכה", "עשה", "בו", "שלא", "בעמך", "כבעמך", "משא\"כ", "במקלל", "קסבר", "מקשינן", "הכאה", "לקללה"]
def paragraph22 : List String := ["ת\"ר", "(דברים", "כד,", "ז)", "כי", "ימצא", "איש", "גונב", "נפש", "מאחיו", "אין", "לי", "אלא", "איש", "שגנב", "אשה", "מניין", "ת\"ל", "וגונב", "איש"]
def paragraph23 : List String := ["אין", "לי", "אלא", "איש", "שגנב", "בין", "אשה", "ובין", "איש", "ואשה", "שגנבה", "איש", "אשה", "שגנבה", "אשה", "מניין", "ת\"ל", "ומת", "הגנב", "ההוא", "מכל", "מקום"]
def paragraph24 : List String := ["תניא", "אידך", "כי", "ימצא", "איש", "גונב", "נפש", "מאחיו", "אחד", "הגונב", "את", "האיש", "ואחד", "הגונב", "את", "האשה", "ואחד", "גר", "ואחד", "עבד", "משוחרר", "וקטן", "חייב", "גנבו", "ולא", "מכרו", "מכרו", "ועדיין", "ישנו", "ברשותו", "פטור", "מכרו", "לאביו", "או", "לאחיו", "או", "לאחד", "מן", "הקרובים", "חייב", "הגונב", "את", "העבדים", "פטור"]
def context85bp8 : List String := ["דתניא", "(ויקרא", "כ,", "ב)", "איש", "איש", "מה", "ת\"ל", "איש", "איש", "לרבות", "בת", "טומטום", "ואנדרוגינוס", "אשר", "יקלל", "את", "אביו", "ואת", "אמו", "אין", "לי", "אלא", "אביו", "ואמו", "אביו", "שלא", "אמו", "אמו", "שלא", "אביו", "מניין", "ת\"ל", "אביו", "ואמו", "קלל", "אביו", "קלל", "אמו", "קלל", "דברי", "ר'", "יאשיה"]
def context85bp9 : List String := ["ר'", "יונתן", "אומר", "משמע", "שניהן", "כאחד", "ומשמע", "אחד", "ואחד", "בפני", "עצמו", "עד", "שיפרט", "לך", "הכתוב", "יחדיו"]
def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph22 ++ paragraph23 ++ paragraph24

inductive Source where
  | repetition | exodus | close
  deriving DecidableEq
open TheSonAndTheOtherPerson
def afterDeath (yoshiya : Bool) := if yoshiya then Source.exodus else Source.close
def inclusion (yoshiya : Bool) := if yoshiya then Source.repetition else Source.exodus
def firstTwo (maleTaker maleTaken : Bool) := maleTaker || maleTaken
def completed (sold retained exempt : Bool) := sold && !retained && !exempt

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yoshiah» then decide ((context85bp8.drop 40).take 3 = ["דברי", "ר'", "יאשיה"]) else
  if p = «rabbi-yonatan» then decide ((context85bp9.drop 0).take 3 = ["ר'", "יונתן", "אומר"]) else
  false

theorem differentUses (y : Bool) :
    (inPassage «rabbi-yoshiah» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (context85bp8.drop 8).take 6 = ["איש", "איש", "לרבות", "בת", "טומטום", "ואנדרוגינוס"] ∧
     (words.drop 2).take 7 = ["נפקא", "ליה", "מומקלל", "אביו", "ואמו", "מות", "יומת"] ∧
     (words.drop 10).take 7 = ["ההוא", "מיבעי", "ליה", "לרבות", "בת", "טומטום", "ואנדרוגינוס"] ∧
     (words.drop 21).take 5 = ["דברה", "תורה", "כלשון", "בני", "אדם"]) ∧
    (afterDeath y ≠ inclusion y ∧ (afterDeath y = .exodus ↔ inclusion y ≠ .exodus)) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem sameConduct (r w : Bool) :
    ((words.drop 38).take 4 = ["קסבר", "מקשינן", "הכאה", "לקללה"]) ∧
    ((appliesTo r w false && !appliesTo r w false) = false ∧ (!appliesTo r w false = true ↔ r = false ∨ w = false)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases w <;> decide

theorem oneMissingPair (a b : Bool) :
    ((words.drop 52).take 7 = ["אין", "לי", "אלא", "איש", "שגנב", "אשה", "מניין"] ∧
     (words.drop 74).take 4 = ["אשה", "שגנבה", "אשה", "מניין"]) ∧
    (firstTwo a b = false ↔ a = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem saleAndControl (r : Bool) :
    ((words.drop 107).take 8 = ["גנבו", "ולא", "מכרו", "מכרו", "ועדיין", "ישנו", "ברשותו", "פטור"] ∧
     (words.drop 115).take 9 = ["מכרו", "לאביו", "או", "לאחיו", "או", "לאחד", "מן", "הקרובים", "חייב"]) ∧
    (completed true r false = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TwoReadingsAndTheFourthCombination
