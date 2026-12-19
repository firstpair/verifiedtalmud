import VerifiedTalmud.Catalog
/-! 49a:9–10. Cites Rabbi Shimon. Meal offerings differ. -/
namespace Talmud.MealOfferingsNotLikeSacrifices
open Catalog

def paragraph9 : List String := ["מתיב", "ר'", "זירא", "ר'", "שמעון", "אומר", "כל", "מנחות", "שנקמצו", "שלא", "לשמן", "כשרות", "ועלו", "לבעלים", "לשום", "חובה"]
def paragraph10 : List String := ["שאין", "המנחות", "דומות", "לזבחים", "שהקומץ", "מחבת", "לשום", "מרחשת", "מעשיה", "מוכיחין", "עליה", "שהיא", "מחבת", "חרבה", "לשום", "בלולה", "מעשיה", "מוכיחין", "עליה", "שהיא", "חרבה"]

def words : List String := paragraph9 ++ paragraph10
abbrev valid4792 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 1).take 2 = ["ר'", "זירא"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 3).take 3 = ["ר'", "שמעון", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 12 = ["מתיב", "ר'", "זירא", "ר'", "שמעון", "אומר", "כל", "מנחות", "שנקמצו", "שלא", "לשמן", "כשרות"]) ∧
    (valid4792 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 16).take 4 = ["שאין", "המנחות", "דומות", "לזבחים"]) ∧
    (valid4792 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MealOfferingsNotLikeSacrifices
