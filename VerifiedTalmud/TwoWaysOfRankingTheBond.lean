import VerifiedTalmud.Catalog
/-! 24a:7, 24a:13–14. Read the disjunction as an implication within the stated general class. Do not infer that a prior warning by itself suffices for drinking in either excluded case. Rabbi Yonatan’s criterion favors betrothal effected by this man. Rabbi Yoshiya’s criterion favors the bond needing no entry into the wedding canopy. The two criteria select opposite candidates for the stronger bond. -/
namespace Talmud.TwoWaysOfRankingTheBond
open Catalog

def paragraph7 : List String := ["ושאר", "כל", "הנשים", "או", "שותות", "או", "לא", "נוטלות", "כתובה", "אשת", "כהן", "שותה", "ומותרת", "לבעלה", "אשת", "סריס", "שותה"]
def paragraph13 : List String := ["מר", "אלימא", "ליה", "ארוסה", "דקידושי", "דידיה", "וסוקלין", "על", "ידו"]
def paragraph14 : List String := ["ומר", "אלימא", "ליה", "שומרת", "יבם", "דלא", "מיחסרא", "מסירה", "לחופה"]
def context24ap12 : List String := ["ר'", "יונתן", "אומר", "תחת", "אישך", "פרט", "לשומרת", "יבם", "אוציא", "שומרת", "יבם", "ולא", "אוציא", "את", "ארוסה", "תלמוד", "לומר", "אשר", "תשטה", "אשה", "תחת", "אישה", "פרט", "לארוסה"]
def context24ap11 : List String := ["ומתני'", "מני", "רבי", "יונתן", "היא", "דתניא", "תחת", "אישך", "פרט", "לארוסה", "יכול", "שאני", "מוציא", "אף", "שומרת", "יבם", "ת\"ל", "איש", "איש", "דברי", "רבי", "יאשיה"]
def context24ap10 : List String := ["גמ׳", "מישתא", "הוא", "דלא", "שתייא", "הא", "קנוי", "מקני", "לה", "מה\"מ", "דת\"ר", "(במדבר", "ה,", "יב)", "דבר", "אל", "בני", "ישראל", "ואמרת", "לרבות", "ארוסה", "ושומרת", "יבם", "לקינוי"]
def words : List String := paragraph7 ++ paragraph13 ++ paragraph14

def stronger (ownAct betrothed : Bool) := ownAct == betrothed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonatan» then decide ((context24ap12.drop 0).take 3 = ["ר'", "יונתן", "אומר"]) else
  if p = «rabbi-yoshiah» then decide ((context24ap11.drop 19).take 3 = ["דברי", "רבי", "יאשיה"]) else
  false

theorem generalClass (drinks collects : Bool) :
    ((context24ap10.drop 19).take 5 = ["לרבות", "ארוסה", "ושומרת", "יבם", "לקינוי"] ∧
     (words.drop 0).take 9 = ["ושאר", "כל", "הנשים", "או", "שותות", "או", "לא", "נוטלות", "כתובה"] ∧
     (words.drop 14).take 3 = ["אשת", "סריס", "שותה"]) ∧
    ((drinks || !collects) = true ↔ (collects = true → drinks = true)) := by
  refine ⟨by decide, ?_⟩
  cases drinks <;> cases collects <;> decide

theorem opposingCriteria (b : Bool) :
    (inPassage «rabbi-yonatan» = true ∧
     inPassage «rabbi-yoshiah» = true ∧
     (context24ap11.drop 8).take 2 = ["פרט", "לארוסה"] ∧
     (context24ap12.drop 5).take 3 = ["פרט", "לשומרת", "יבם"] ∧
     (words.drop 17).take 6 = ["מר", "אלימא", "ליה", "ארוסה", "דקידושי", "דידיה"] ∧
     (words.drop 26).take 9 = ["ומר", "אלימא", "ליה", "שומרת", "יבם", "דלא", "מיחסרא", "מסירה", "לחופה"]) ∧
    (stronger true b ≠ stronger false b ∧ stronger true b = stronger false (!b)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TwoWaysOfRankingTheBond
