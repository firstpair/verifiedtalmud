import VerifiedTalmud.Catalog
/-! 5b:2–3. The flag records that he would turn back on learning the facts. The tanna, Rabbi Shimon ben Yose, is not linked to a catalog entry. The condition is evaluated for the particular sin. Rav Hamnuna has namesakes and is not modeled. -/
namespace Talmud.OfferingOnlyIfHeWouldRepent
open Catalog

def paragraph2 : List String := ["ר\"ש", "בן", "יוסי", "אומר", "משום", "ר\"ש", "(ויקרא", "ד,", "כב)", "אשר", "לא", "תעשינה", "בשגגה", "ואשם", "השב", "מידיעתו", "מביא", "קרבן", "על", "שגגתו", "אינו", "שב", "מידיעתו", "אינו", "מביא", "קרבן", "על", "שגגתו"]
def paragraph3 : List String := ["ואמרינן", "מאי", "בינייהו", "ואמר", "רב", "המנונא", "מומר", "לאכול", "חלב", "והביא", "קרבן", "על", "הדם", "איכא", "בינייהו"]

def words : List String := paragraph2 ++ paragraph3
abbrev brings (wouldRetract : Bool) := wouldRetract

theorem textualCase (r : Bool) :
    ((words.drop 14).take 6 = ["השב", "מידיעתו", "מביא", "קרבן", "על", "שגגתו"]) ∧
    (brings r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 34).take 7 = ["מומר", "לאכול", "חלב", "והביא", "קרבן", "על", "הדם"]) ∧
    (brings a ≠ brings b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.OfferingOnlyIfHeWouldRepent
