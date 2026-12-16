import VerifiedTalmud.Catalog
/-! 127a:1–2. In the case under discussion both Ameimar’s inheritance argument and Rav Sheizvi’s eighth day argument look back to birth. Track whether status is established both then and later. This compares a common necessary condition across the two discussions. The consequences of the two rulings remain distinct. -/
namespace Talmud.TwoBirthTimeConditions
open Catalog

def paragraph1 : List String := ["אמימר", "אמר", "אף", "אינו", "ממעט", "חלק", "בכורה", "שנא'", "(דברים", "כא,", "טו)", "וילדה", "לו", "בנים", "עד", "שיהא", "בן", "בשעת", "לידה"]
def paragraph2 : List String := ["רב", "שיזבי", "אמר", "אף", "אינו", "נימול", "לשמנה", "דאמר", "קרא", "(ויקרא", "יב,", "ב)", "אשה", "כי", "תזריע", "וילדה", "זכר", "וביום", "השמיני", "ימול", "עד", "שיהא", "זכר", "משעת", "לידה"]

def words : List String := paragraph1 ++ paragraph2
abbrev counted111 (atBirth later : Bool) := atBirth && later

def inPassage (p : Person) : Bool :=
  if p = «amemar» then decide ((words.drop 0).take 1 = ["אמימר"]) else
  if p = «rav-sheizvi» then decide ((words.drop 19).take 2 = ["רב", "שיזבי"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «rav-sheizvi» = true ∧
     (words.drop 0).take 7 = ["אמימר", "אמר", "אף", "אינו", "ממעט", "חלק", "בכורה"] ∧
     (words.drop 14).take 5 = ["עד", "שיהא", "בן", "בשעת", "לידה"] ∧
     (words.drop 19).take 3 = ["רב", "שיזבי", "אמר"] ∧
     (words.drop 39).take 5 = ["עד", "שיהא", "זכר", "משעת", "לידה"]) ∧
    (counted111 false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (b l : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «rav-sheizvi» = true ∧
     (words.drop 14).take 5 = ["עד", "שיהא", "בן", "בשעת", "לידה"] ∧
     (words.drop 39).take 5 = ["עד", "שיהא", "זכר", "משעת", "לידה"]) ∧
    (counted111 b l ≠ l ↔ b = false ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases l <;> decide

end Talmud.TwoBirthTimeConditions
