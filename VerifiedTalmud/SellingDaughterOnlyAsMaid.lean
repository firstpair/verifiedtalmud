import VerifiedTalmud.Catalog
/-! 19b:14–17. The first flag marks that the verse allows a sale as a maidservant only, the second a condition against what the Torah states. Since the verse allows it, the condition is not against the Torah. The first flag marks a lesson already taught by another verse (“if she does not please her master”), the second that the words need a meaning. Since sale to those of flawed lineage is already taught, the words are free for another lesson. -/
namespace Talmud.SellingDaughterOnlyAsMaid
open Catalog

def paragraph14 : List String := ["אמר", "חזקיה", "שאני", "הכא", "דאמר", "קרא", "(שמות", "כא,", "ז)", "לאמה", "פעמים", "שאינו", "מוכרה", "אלא", "לאמה", "בלבד"]
def paragraph15 : List String := ["ורבנן", "האי", "לאמה", "מאי", "עבדי", "ליה", "האי", "מיבעי", "להו", "לכדתניא", "לאמה", "מלמד", "שמוכרה", "לפסולים"]
def paragraph16 : List String := ["והלא", "דין", "הוא", "אם", "מקדשה", "לפסולים", "לא", "ימכרנה", "לפסולים", "מה", "למקדשה", "לפסולים", "שכן", "אדם", "מקדש", "את", "בתו", "כשהיא", "נערה", "ימכרנה", "לפסולים", "שאין", "אדם", "מוכר", "את", "בתו", "כשהיא", "נערה", "ת\"ל", "לאמה", "מלמד", "שמוכרה", "לפסולין"]
def paragraph17 : List String := ["ר'", "אליעזר", "אומר", "אם", "ללמד", "שמוכרה", "לפסולין", "הרי", "כבר", "נאמר", "(שמות", "כא,", "ח)", "אם", "רעה", "בעיני", "אדוניה", "שרעה", "בנישואיה", "מה", "ת\"ל", "לאמה", "מלמד", "שמוכרה"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
abbrev stipulationHolds (maidOnlyAllowed againstTorah : Bool) := maidOnlyAllowed || !againstTorah
abbrev freed (taughtElsewhere needed : Bool) := taughtElsewhere && needed

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 0).take 3 = ["אמר", "חזקיה", "שאני"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 63).take 4 = ["ר'", "אליעזר", "אומר", "אם"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 10).take 6 = ["פעמים", "שאינו", "מוכרה", "אלא", "לאמה", "בלבד"]) ∧
    (stipulationHolds true a = true ∧ stipulationHolds false true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (n : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 70).take 3 = ["הרי", "כבר", "נאמר"]) ∧
    (freed true true = true ∧ freed false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.SellingDaughterOnlyAsMaid
