import VerifiedTalmud.Catalog
/-! 26b:10–11. The flags mark redemption back to its former status and redemption as a purchased field. “Any more” teaches it cannot be redeemed to be as it was, but it can be redeemed to stand before him like a purchased field. The flags mark redemption by the owner and Rabbi Eliezer’s view. Rabbi Eliezer: even if the owner redeemed it, it goes out to the priests at the jubilee, as does an unredeemed field. -/
namespace Talmud.RedeemedFieldLeavesInTheJubilee
open Catalog

def paragraph10 : List String := ["ואי", "כתב", "רחמנא", "לא", "יגאל", "ולא", "כתב", "עוד", "הוה", "אמינא", "לא", "תיפרוק", "כלל", "כתב", "רחמנא", "עוד", "לכמות", "שהיתה", "אינה", "נגאלת", "אבל", "נגאלת", "שתהא", "לפניו", "כשדה", "מקנה"]
def paragraph11 : List String := ["מאי", "הוי", "עלה", "ת\"ש", "ר'", "אליעזר", "אומר", "גאלה", "בעלים", "ביובל", "שני", "יוצאה", "לכהנים", "ביובל"]

def words : List String := paragraph10 ++ paragraph11
abbrev redeemable (asBefore asPurchased : Bool) : Bool := !asBefore && asPurchased
abbrev toPriests (redeemedByOwner eliezerView : Bool) : Bool := eliezerView || !redeemedByOwner

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 30).take 2 = ["ר'", "אליעזר"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 16).take 4 = ["לכמות", "שהיתה", "אינה", "נגאלת"]) ∧
    (redeemable true p = false ∧ redeemable false true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 33).take 7 = ["גאלה", "בעלים", "ביובל", "שני", "יוצאה", "לכהנים", "ביובל"]) ∧
    (toPriests true true = true ∧ toPriests false v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.RedeemedFieldLeavesInTheJubilee
