import VerifiedTalmud.Catalog
/-! 15b:10–12. The groups are numbered in the story. The flags record leaving the study of Torah and turning to the meal. He tells the students who stayed that he did not mean them. -/
namespace Talmud.SixGroupsLeaveTheLecture
open Catalog

def paragraph10 : List String := ["תנו", "רבנן", "מעשה", "ברבי", "אליעזר", "שהיה", "יושב", "ודורש", "כל", "היום", "כולו", "בהלכות", "יום", "טוב", "יצתה", "כת", "ראשונה", "אמר", "הללו", "בעלי", "פטסין", "כת", "שניה", "אמר", "הללו", "בעלי", "חביות", "כת", "שלישית", "אמר", "הללו", "בעלי", "כדין"]
def paragraph11 : List String := ["כת", "רביעית", "אמר", "הללו", "בעלי", "לגינין", "כת", "חמישית", "אמר", "הללו", "בעלי", "כוסות", "התחילו", "כת", "ששית", "לצאת", "אמר", "הללו", "בעלי", "מארה"]
def paragraph12 : List String := ["נתן", "עיניו", "בתלמידים", "התחילו", "פניהם", "משתנין", "אמר", "להם", "בני", "לא", "לכם", "אני", "אומר", "אלא", "להללו", "שיצאו", "שמניחים", "חיי", "עולם", "ועוסקים", "בחיי", "שעה"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev blamed (leavesEternalLife pursuesPassingLife : Bool) := leavesEternalLife && pursuesPassingLife

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 2).take 3 = ["מעשה", "ברבי", "אליעזר"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 45).take 4 = ["התחילו", "כת", "ששית", "לצאת"]) ∧
    (n + 1 = 6 → n = 5) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (e t : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 69).take 6 = ["שמניחים", "חיי", "עולם", "ועוסקים", "בחיי", "שעה"]) ∧
    (blamed e t = true ↔ e = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases t <;> decide

end Talmud.SixGroupsLeaveTheLecture
