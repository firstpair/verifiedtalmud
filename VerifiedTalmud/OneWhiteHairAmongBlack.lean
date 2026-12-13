import VerifiedTalmud.Catalog
/-! 94b:9. With the other conditions held fixed, the Sages ordinarily require two hairs and Rabbi Eliezer one. For selective removal of white hairs among black the two tests coincide at every count. Without selective removal, the lower threshold is met and the higher missed exactly at one hair. -/
namespace Talmud.OneWhiteHairAmongBlack
open Catalog

def words : List String := ["תניא", "נמי", "הכי", "הנוטל", "מלא", "פי", "הזוג", "בשבת", "חייב", "וכמה", "מלא", "פי", "הזוג", "שתים", "רבי", "אליעזר", "אומר", "אחת", "ומודים", "חכמים", "לר\"א", "במלקט", "לבנות", "מתוך", "שחורות", "שאפילו", "אחת", "חייב", "ודבר", "זה", "אף", "בחול", "אסור", "משום", "שנאמר", "(דברים", "כב,", "ה)", "לא", "ילבש", "גבר", "שמלת", "אשה"]

def countEnough (eliezer selective : Bool) (n : Nat) := (if eliezer || selective then 1 else 2) ≤ n

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 14).take 2 = ["רבי", "אליעזר"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 9).take 9 = ["וכמה", "מלא", "פי", "הזוג", "שתים", "רבי", "אליעזר", "אומר", "אחת"] ∧
     (words.drop 21).take 7 = ["במלקט", "לבנות", "מתוך", "שחורות", "שאפילו", "אחת", "חייב"]) ∧
    (countEnough true true n ↔ countEnough false true n) := by
  refine ⟨by decide, ?_⟩
  simp [countEnough]

theorem consequence (n : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 13).take 5 = ["שתים", "רבי", "אליעזר", "אומר", "אחת"] ∧
     (words.drop 18).take 3 = ["ומודים", "חכמים", "לר\"א"]) ∧
    ((countEnough true false n ∧ ¬ countEnough false false n) ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  simp [countEnough] <;> omega

end Talmud.OneWhiteHairAmongBlack
