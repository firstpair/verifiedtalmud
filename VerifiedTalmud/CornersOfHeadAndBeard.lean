import VerifiedTalmud.Catalog
/-! 20a:10–11. Two on the head, one on each side, and five on the beard, two on each side and one below. The first flag marks removal with a razor and the second Rabbi Eliezer’s view, who also makes tweezers or a plane liable. -/
namespace Talmud.CornersOfHeadAndBeard
open Catalog

def paragraph10 : List String := ["על", "הראש", "שתים", "אחת", "מכאן", "ואחת", "מכאן", "על", "הזקן", "שתים", "מכאן", "ושתים", "מכאן", "ואחת", "מלמטה", "רבי", "אליעזר", "אומר", "אם", "ניטלו", "כולן", "כאחת", "אינו", "חייב", "אלא", "אחת"]
def paragraph11 : List String := ["ואינו", "חייב", "עד", "שיטלנו", "בתער", "רבי", "אליעזר", "אומר", "אפילו", "לקטו", "במלקט", "או", "ברהיטני", "חייב:"]

def words : List String := paragraph10 ++ paragraph11
abbrev corners (head beard : Nat) : Nat := head + beard
abbrev liableBeard (razor eliezer : Bool) := razor || eliezer

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 16).take 1 = ["אליעזר"]) else
  false

theorem textualCase (h b : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 15 = ["על", "הראש", "שתים", "אחת", "מכאן", "ואחת", "מכאן", "על", "הזקן", "שתים", "מכאן", "ושתים", "מכאן", "ואחת", "מלמטה"]) ∧
    (h = 1 + 1 → b = 2 + 2 + 1 → corners h b = 7) := by
  refine ⟨by decide, ?_⟩
  unfold corners
  omega

theorem consequence (r e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 34).take 6 = ["אפילו", "לקטו", "במלקט", "או", "ברהיטני", "חייב:"]) ∧
    (liableBeard r e = false ↔ r = false ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases e <;> decide

end Talmud.CornersOfHeadAndBeard
