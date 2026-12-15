import VerifiedTalmud.Catalog
/-! 47a:8–11. Compare waiting for a majority with waiting for every participant. Count completed and pending responses separately. Distinguish lengthening from excess using symbolic bounds. The passage gives no numerical duration. -/
namespace Talmud.MajorityCompletionAndTheLengthOfAmen
open Catalog

def paragraph8 : List String := ["א\"ל", "רמי", "בר", "חמא", "מ\"ש", "רובא", "דאכתי", "לא", "כליא", "ברכה", "מיעוטא", "נמי", "לא", "כליא", "ברכה"]
def paragraph9 : List String := ["א\"ל", "שאני", "אומר", "כל", "העונה", "אמן", "יותר", "מדאי", "אינו", "אלא", "טועה:"]
def paragraph10 : List String := ["ת\"ר", "אין", "עונין", "לא", "אמן", "חטופה", "ולא", "אמן", "קטופה", "ולא", "אמן", "יתומה", "ולא", "יזרוק", "ברכה", "מפיו"]
def paragraph11 : List String := ["בן", "עזאי", "אומר", "כל", "העונה", "אמן", "יתומה", "יהיו", "בניו", "יתומים", "חטופה", "יתחטפו", "ימיו", "קטופה", "יתקטפו", "ימיו", "וכל", "המאריך", "באמן", "מאריכין", "לו", "ימיו", "ושנותיו"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
abbrev majorityDone (done pending : Nat) := pending < done
abbrev measuredLength (usual actual excessive : Nat) := usual < actual ∧ actual ≤ excessive

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 1).take 3 = ["רמי", "בר", "חמא"]) else
  if p = «shimon-b-azzai» then decide ((words.drop 42).take 2 = ["בן", "עזאי"]) else
  false

theorem textualCase (d p : Nat) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     (words.drop 4).take 11 = ["מ\"ש", "רובא", "דאכתי", "לא", "כליא", "ברכה", "מיעוטא", "נמי", "לא", "כליא", "ברכה"]) ∧
    (majorityDone d p ∧ p ≠ 0 ↔ 1 ≤ p ∧ p+1 ≤ d) := by
  refine ⟨by decide, ?_⟩
  unfold majorityDone
  omega

theorem consequence (u e : Nat) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     (words.drop 18).take 8 = ["כל", "העונה", "אמן", "יותר", "מדאי", "אינו", "אלא", "טועה:"] ∧
     (words.drop 58).take 7 = ["וכל", "המאריך", "באמן", "מאריכין", "לו", "ימיו", "ושנותיו"]) ∧
    ((∃ t, measuredLength u t e) ↔ u < e) := by
  refine ⟨by decide, ?_⟩
  unfold measuredLength
  constructor
  · rintro ⟨t, h, k⟩
    omega
  · intro h
    exact ⟨e, h, Nat.le_refl e⟩

end Talmud.MajorityCompletionAndTheLengthOfAmen
