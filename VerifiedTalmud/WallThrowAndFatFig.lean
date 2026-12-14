import VerifiedTalmud.Catalog
/-! 99b:9–11. Heights are in handbreadths. The Mishna separates below ten from above ten; nine and eleven are sample values. Rabbi Yoḥanan explains the Mishna with a fat fig. The answer is that an object not left there permanently does not reduce the distance; the value 3 stands for any reduced distance. -/
namespace Talmud.WallThrowAndFatFig
open Catalog

def paragraph9 : List String := ["תיפשוט", "ליה", "מדידיה", "דתנן", "הזורק", "ארבע", "אמות", "בכותל", "למעלה", "מעשרה", "טפחים", "כזורק", "באויר", "למטה", "מעשרה", "כזורק", "בארץ", "והזורק", "בארץ", "ארבע", "אמות", "חייב", "והוינן", "בה", "והא", "לא", "נח"]
def paragraph10 : List String := ["ואמר", "רבי", "יוחנן", "בדבילה", "שמינה", "שנינו", "ואמאי", "הא", "קא", "ממעט", "מארבע", "אמות"]
def paragraph11 : List String := ["התם", "לא", "מבטל", "ליה", "הכא", "מבטל", "ליה"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev likeGround (height : Nat) : Bool := decide (height < 10)
abbrev distance (nullified : Bool) : Nat := if nullified then 3 else 4

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 28).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 9 = ["למעלה", "מעשרה", "טפחים", "כזורק", "באויר", "למטה", "מעשרה", "כזורק", "בארץ"]) ∧
    (likeGround 9 = true ∧ likeGround 11 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 30).take 3 = ["בדבילה", "שמינה", "שנינו"] ∧
     (words.drop 39).take 7 = ["התם", "לא", "מבטל", "ליה", "הכא", "מבטל", "ליה"]) ∧
    (distance n = 4 ↔ n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.WallThrowAndFatFig
