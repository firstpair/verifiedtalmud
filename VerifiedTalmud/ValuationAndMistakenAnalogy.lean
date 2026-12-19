import VerifiedTalmud.Catalog
/-! 20a:19–21. On Rabbi Meir’s reading, Rav Giddel in Rav’s name requires assessment. A possible mistake about a limb would separate it from the vessel under the rejected alternative. Use the passage’s own classification of a part on which life depends, including the leg from the knee upward. The proposed mistake does not change that set. -/
namespace Talmud.ValuationAndMistakenAnalogy
open Catalog

def paragraph19 : List String := ["מהו", "דתימא", "התם", "הוא", "דאדם", "יודע", "שאין", "ערך", "לכלי", "וגמר", "ואמר", "לשם", "דמים", "אבל", "הכא", "מיטעא", "קטעי", "דסבר", "כי", "היכי", "דאיכא", "ערך", "ראשי", "וערך", "כבידי", "איכא", "נמי", "ערך", "ידי", "וערך", "רגלי", "אבל", "דמי", "לא", "קאמר", "קמ\"ל:"]
def paragraph20 : List String := ["ערך", "ראשי", "וערך", "כבידי", "נותן", "ערך", "כולו:", "מ\"ט", "נפשות", "קאמר", "רחמנא:"]
def paragraph21 : List String := ["זה", "הכלל", "דבר", "שהנשמה", "תלויה", "בו", "כו':", "לאתויי", "מן", "הארכובה", "ולמעלה:"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
def context20ap16 : List String := ["ערך", "ידי", "ורגלי", "עלי", "וכו':", "א\"ר", "גידל", "אמר", "רב", "ונותן", "דמיה"]
def context20ap17 : List String := ["והא", "לא", "אמר", "כלום", "קתני", "לא", "אמר", "כלום", "לרבנן", "ונותן", "דמיה", "לר\"מ"]
def context20ap18 : List String := ["הא", "אמרה", "חדא", "זימנא", "דא\"ר", "גידל", "א\"ר", "האומר", "ערך", "כלי", "זה", "עלי", "נותן", "דמיו"]
inductive ObjectOfVow where
  | vessel | forearm | lowerLeg | head | liver | aboveKnee
  deriving DecidableEq
inductive Payment where
  | none | assessed | whole
  deriving DecidableEq
def payment (mistakeExcuses : Bool) : ObjectOfVow → Payment
  | .vessel => .assessed
  | .forearm | .lowerLeg => if mistakeExcuses then .none else .assessed
  | _ => .whole
def inPassage (p : Person) : Bool :=
  if p = «rav-giddel» then decide ((context20ap16.drop 5).take 2 = ["א\"ר", "גידל"]) else
  if p = «rav» then decide ((context20ap16.drop 7).take 2 = ["אמר", "רב"]) else
  if p = «rabbi-meir» then decide ((context20ap17.drop 11).take 1 = ["לר\"מ"]) else
  false

theorem textualCase (v : ObjectOfVow) :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 4).take 5 = ["דאדם", "יודע", "שאין", "ערך", "לכלי"] ∧
     (words.drop 13).take 4 = ["אבל", "הכא", "מיטעא", "קטעי"] ∧
     (words.drop 31).take 5 = ["אבל", "דמי", "לא", "קאמר", "קמ\"ל:"]) ∧
    (((context20ap18.drop 7).take 7 = ["האומר", "ערך", "כלי", "זה", "עלי", "נותן", "דמיו"]) ∧ (payment true v ≠ payment false v ↔ v = .forearm ∨ v = .lowerLeg)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (mistake : Bool) (v : ObjectOfVow) :
    ((words.drop 36).take 7 = ["ערך", "ראשי", "וערך", "כבידי", "נותן", "ערך", "כולו:"] ∧
     (words.drop 49).take 4 = ["דבר", "שהנשמה", "תלויה", "בו"] ∧
     (words.drop 54).take 4 = ["לאתויי", "מן", "הארכובה", "ולמעלה:"]) ∧
    (((context20ap18.drop 7).take 7 = ["האומר", "ערך", "כלי", "זה", "עלי", "נותן", "דמיו"]) ∧ (payment mistake v = .whole ↔ v = .head ∨ v = .liver ∨ v = .aboveKnee)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases mistake <;> cases v <;> decide

end Talmud.ValuationAndMistakenAnalogy
