import VerifiedTalmud.Catalog
/-! 36b:13–14. The count of items is the number of goods named. When the oath denies them only in general he owes one offering; when the oath names each, he owes one for each. Rabbi Meir extends this even to single grains. The flags record whether the defendant would pay on his own admission and whether the oath was false. A fine is not paid on one’s own admission, so on Rabbi Shimon’s view no offering is owed for it; the Sages answer that shame and damage are paid on admission. -/
namespace Talmud.OathPerItemAndFine
open Catalog

def paragraph13 : List String := ["תן", "לי", "חטין", "ושעורין", "וכוסמין", "שיש", "לי", "בידך", "שבועה", "שאין", "לך", "בידי", "אינו", "חייב", "אלא", "אחת", "שבועה", "שאין", "לך", "בידי", "חטין", "ושעורין", "וכוסמין", "חייב", "על", "כל", "אחת", "ואחת", "רבי", "מאיר", "אומר", "אפילו", "אמר", "חטה", "ושעורה", "וכוסמת", "חייב", "על", "כל", "אחת", "ואחת"]
def paragraph14 : List String := ["אנסת", "ופיתית", "את", "בתי", "והוא", "אומר", "לא", "אנסתי", "ולא", "פיתיתי", "משביעך", "אני", "ואמר", "אמן", "חייב", "רבי", "שמעון", "פוטר", "שאינו", "משלם", "קנס", "על", "פי", "עצמו", "אמרו", "לו", "אע\"פ", "שאינו", "משלם", "קנס", "על", "פי", "עצמו", "משלם", "בשת", "ופגם", "על", "פי", "עצמו"]

def words : List String := paragraph13 ++ paragraph14
abbrev offerings (items : Nat) (each : Bool) : Nat := if each then items else 1
abbrev offeringLiable (paysOnAdmission falseOath : Bool) := paysOnAdmission && falseOath

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 28).take 2 = ["רבי", "מאיר"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 56).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 16).take 12 = ["שבועה", "שאין", "לך", "בידי", "חטין", "ושעורין", "וכוסמין", "חייב", "על", "כל", "אחת", "ואחת"]) ∧
    (offerings k true = k ∧ offerings k false = 1 ∧ offerings 3 true = 3) := by
  refine ⟨by decide, ?_⟩
  simp [offerings]

theorem consequence (p o : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 56).take 9 = ["רבי", "שמעון", "פוטר", "שאינו", "משלם", "קנס", "על", "פי", "עצמו"]) ∧
    (offeringLiable false o = false ∧ (offeringLiable p o = true ↔ p = true ∧ o = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases o <;> decide

end Talmud.OathPerItemAndFine
