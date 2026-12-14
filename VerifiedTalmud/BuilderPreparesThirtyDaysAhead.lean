import VerifiedTalmud.Catalog
/-! 118b:2–3. The flags mark immediate removal and Rabban Shimon ben Gamliel’s view; the number counts the days before the work. Manure taken out must be carried on at once; left lying it is not permitted on the first tanna’s view. Rabban Shimon ben Gamliel (taken as the Tanna of Usha, Rabban Shimon ben Gamliel II, as in the Mishna generally) allows preparing the work up to thirty days before; the model counts days and allows thirty but not thirty-one. -/
namespace Talmud.BuilderPreparesThirtyDaysAhead
open Catalog

def paragraph2 : List String := ["מתני׳", "המוציא", "זבל", "לרשות", "הרבים", "המוציא", "מוציא", "והמזבל", "מזבל", "אין", "שורין", "טיט", "ברשות", "הרבים", "ואין", "לובנים", "לבנים", "אבל", "גובלין", "טיט", "ברשות", "הרבים", "אבל", "לא", "לבנים"]
def paragraph3 : List String := ["הבונה", "ברשות", "הרבים", "המביא", "אבנים", "מביא", "והבונה", "בונה", "ואם", "הזיק", "משלם", "מה", "שהזיק", "רבן", "שמעון", "בן", "גמליאל", "אומר", "אף", "מתקן", "הוא", "את", "מלאכתו", "לפני", "שלשים", "יום:"]

def words : List String := paragraph2 ++ paragraph3
abbrev mayLeave (removedAtOnce rsbgView : Bool) (daysBefore : Nat) : Bool := removedAtOnce || (rsbgView && decide (daysBefore ≤ 30))

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 38).take 5 = ["רבן", "שמעון", "בן", "גמליאל", "אומר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 5).take 4 = ["המוציא", "מוציא", "והמזבל", "מזבל"]) ∧
    (mayLeave true r 0 = true ∧ mayLeave false false 0 = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 43).take 7 = ["אף", "מתקן", "הוא", "את", "מלאכתו", "לפני", "שלשים"]) ∧
    (mayLeave false true 30 = true ∧ mayLeave false true 31 = false ∧ mayLeave false false 30 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BuilderPreparesThirtyDaysAhead
