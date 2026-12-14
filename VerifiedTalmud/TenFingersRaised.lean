import VerifiedTalmud.Catalog
/-! 104a:6. Count ten fingers including one little finger. Rabbi declares that not even one finger took benefit. -/
namespace Talmud.TenFingersRaised
open Catalog

def words : List String := ["בשעת", "פטירתו", "של", "רבי", "זקף", "עשר", "אצבעותיו", "כלפי", "מעלה", "אמר", "רבש\"ע", "גלוי", "וידוע", "לפניך", "שיגעתי", "בעשר", "אצבעותי", "בתורה", "ולא", "נהניתי", "אפילו", "באצבע", "קטנה", "יהי", "רצון", "מלפניך", "שיהא", "שלום", "במנוחתי", "יצתה", "ב\"ק", "ואמרה", "(ישעיהו", "נז,", "ב)", "יבא", "שלום", "ינוחו", "על", "משכבותם"]

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 2).take 3 = ["של", "רבי", "זקף"]) else
  false

theorem textualCase (f s : Nat) :
    (inPassage «rabi» = true ∧
     (words.drop 4).take 5 = ["זקף", "עשר", "אצבעותיו", "כלפי", "מעלה"]) ∧
    (f = 10 → s = 1 → s ≤ f ∧ f - s = 9) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (f e : Nat) :
    (inPassage «rabi» = true ∧
     (words.drop 14).take 9 = ["שיגעתי", "בעשר", "אצבעותי", "בתורה", "ולא", "נהניתי", "אפילו", "באצבע", "קטנה"]) ∧
    (f = 10 → e = 0 → e < 1 ∧ f - e = 10) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TenFingersRaised
