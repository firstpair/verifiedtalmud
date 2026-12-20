import VerifiedTalmud.Catalog
/-! 68a:3, 68a:4, 68a:5. After the derivation of joint authority in the school of Rabbi Yishmael, use two counters for two olive-bulks. Model a full restriction by two marks and a weakened one by one. This numerical representation only distinguishes the two mechanisms. Take one fully prohibited olive-bulk as the threshold for the sanction in this example. The residual prohibition has positive weight in both cases. Use three possible responses after hearing, affirmation, silence, or annulment. Give affirmation priority in the encoding. With no hearing or with an annulment the particular contrast concerning continued silence is absent. -/
namespace Talmud.SeveringOrWeakeningTwoOlives
open Catalog

def paragraph3 : List String := ["איבעיא", "להו", "בעל", "מיגז", "גייז", "או", "מקליש", "קליש", "היכא", "קא", "מיבעיא", "לן", "כגון", "דנדרה", "מתרין", "זיתין", "ושמע", "ארוס", "והיפר", "לה", "ואכלתנון"]
def paragraph4 : List String := ["אי", "אמרי'", "מיגז", "גייז", "לקייא", "אי", "אמרינן", "מקליש", "קליש", "איסורא", "בעלמא", "הוא", "מאי"]
def paragraph5 : List String := ["תא", "שמע", "אימתי", "אמרו", "מת", "הבעל", "נתרוקנה", "רשות", "לאב", "בזמן", "שלא", "שמע", "הבעל", "קודם", "שימות", "או", "ששמע", "ושתק", "או", "ששמע", "והפר", "ומת", "בו", "ביום", "זו", "היא", "ששנינו", "מת", "הבעל", "נתרוקנה", "רשות", "לאב"]
def context68ap1 : List String := ["דבי", "רבי", "ישמעאל", "תנא", "(במדבר", "ל,", "יז)", "בין", "איש", "לאשתו", "בין", "אב", "לבתו", "מכאן", "לנערה", "המאורסה", "שאביה", "ובעלה", "מפירין", "נדריה", "ולתנא", "דבי", "ר'", "ישמעאל", "אם", "היו", "תהיה", "לאיש", "מאי", "עביד", "ליה"]
def context68bp1 : List String := ["אבל", "אם", "שמע", "וקיים", "או", "ששמע", "ושתק", "ומת", "ביום", "שלאחריו", "אין", "יכול", "להפר"]
def words : List String := paragraph3 ++ paragraph4 ++ paragraph5

def residual (sever : Bool) : Nat × Nat := if sever then (2,0) else (1,1)
abbrev fullUnit (r : Nat × Nat) : Prop := 2 ≤ r.1 ∨ 2 ≤ r.2
def reverts (heard affirmed silent sameDay : Bool) := !heard || (!affirmed && (!silent || sameDay))

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((context68ap1.drop 0).take 3 = ["דבי", "רבי", "ישמעאל"]) else
  false

theorem weight (b : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 2).take 6 = ["בעל", "מיגז", "גייז", "או", "מקליש", "קליש"] ∧
     (words.drop 13).take 3 = ["דנדרה", "מתרין", "זיתין"]) ∧
    ((residual b).1 + (residual b).2 = 2) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem lashes (b : Bool) :
    ((words.drop 23).take 3 = ["מיגז", "גייז", "לקייא"] ∧
     (words.drop 28).take 5 = ["מקליש", "קליש", "איסורא", "בעלמא", "הוא"]) ∧
    ((fullUnit (residual b) ↔ b = true) ∧ 0 < (residual b).1 + (residual b).2) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem silence (h a s : Bool) :
    ((context68bp1.drop 0).take 13 = ["אבל", "אם", "שמע", "וקיים", "או", "ששמע", "ושתק", "ומת", "ביום", "שלאחריו", "אין", "יכול", "להפר"] ∧
     (words.drop 43).take 9 = ["בזמן", "שלא", "שמע", "הבעל", "קודם", "שימות", "או", "ששמע", "ושתק"] ∧
     (words.drop 55).take 3 = ["ומת", "בו", "ביום"]) ∧
    (reverts h a s true ≠ reverts h a s false ↔ h = true ∧ a = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases a <;> cases s <;> decide

end Talmud.SeveringOrWeakeningTwoOlives
