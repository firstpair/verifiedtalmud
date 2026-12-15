import VerifiedTalmud.Catalog
/-! 27b:2–3. View 0 is Rabbi Meir, view 1 the Rabbis; the flag marks a sale to an individual. Rabbi Meir forbids it because it lowers the object’s sanctity. From town to town the object stays sacred to a community, so under every view such a sale is allowed. -/
namespace Talmud.CommunityToIndividualLowersSanctity
open Catalog

def paragraph2 : List String := ["מתני׳", "אין", "מוכרין", "את", "של", "רבים", "ליחיד", "מפני", "שמורידין", "אותו", "מקדושתו", "דברי", "רבי", "מאיר", "אמרו", "לו", "א\"כ", "אף", "לא", "מעיר", "גדולה", "לעיר", "קטנה:"]
def paragraph3 : List String := ["גמ׳", "שפיר", "קאמרי", "ליה", "רבנן", "לר\"מ", "ור\"מ", "מעיר", "גדולה", "לעיר", "קטנה", "מעיקרא", "קדישא", "השתא", "נמי", "קדישא", "מרבים", "ליחיד", "ליכא", "קדושה"]

def words : List String := paragraph2 ++ paragraph3
abbrev maySell (view : Nat) (toIndividual : Bool) : Bool := if view = 0 then !toIndividual else true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 12).take 2 = ["רבי", "מאיר"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 7).take 4 = ["מפני", "שמורידין", "אותו", "מקדושתו"]) ∧
    (maySell 0 i = !i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (v : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 34).take 5 = ["מעיקרא", "קדישא", "השתא", "נמי", "קדישא"]) ∧
    (maySell v false = true) := by
  refine ⟨by decide, ?_⟩
  simp [maySell]

end Talmud.CommunityToIndividualLowersSanctity
