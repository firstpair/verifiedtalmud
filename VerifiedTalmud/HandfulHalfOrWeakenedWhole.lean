import VerifiedTalmud.Catalog
/-! 110a:26–27. Rabbi Yitzḥak Nappaḥa’s question concerns the handful without the frankincense. Model an even remainder and count only the fully permitted portion, not relative severity. Either interpretation permits at most half in full. The argument leaves the two interpretations open. -/
namespace Talmud.HandfulHalfOrWeakenedWhole
open Catalog

def paragraph26 : List String := ["אלא", "אליבא", "דרבנן", "דהכא", "מאי", "מישרא", "שרי", "או", "קליש", "מקלש"]
def paragraph27 : List String := ["תיקו:"]

def words : List String := paragraph26 ++ paragraph27
def context110ap22 : List String := ["גמ׳", "בעי", "ר'", "יצחק", "נפחא", "קומץ", "מהו", "שיתיר", "כנגדו", "בשירים", "מישרא", "שרי", "או", "קלושי", "מיקלש"]
inductive Effect where
  | half | weakened
  deriving DecidableEq
def fullyPermitted (e : Effect) (halfSize : Nat) : Nat :=
  match e with
  | .half => halfSize
  | .weakened => 0
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak-nappaha» then decide ((context110ap22.drop 2).take 3 = ["ר'", "יצחק", "נפחא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yitzhak-nappaha» = true ∧
     (words.drop 1).take 3 = ["אליבא", "דרבנן", "דהכא"] ∧
     (words.drop 5).take 5 = ["מישרא", "שרי", "או", "קליש", "מקלש"]) ∧
    (fullyPermitted .half n ≠ fullyPermitted .weakened n ↔ 0 < n) := by
  refine ⟨by decide, ?_⟩
  simp [fullyPermitted]
  omega

theorem consequence (e : Effect) (n : Nat) :
    (inPassage «rabbi-yitzhak-nappaha» = true ∧
     (words.drop 10).take 1 = ["תיקו:"]) ∧
    (fullyPermitted e n ≤ n) := by
  refine ⟨by decide, ?_⟩
  cases e <;> simp [fullyPermitted]

end Talmud.HandfulHalfOrWeakenedWhole
