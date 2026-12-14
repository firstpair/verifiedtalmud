import VerifiedTalmud.Catalog
/-! 56a:12. Count each listed category once. Rabbi Shimon’s statement begins here and continues beyond this paragraph. Take four and five as the multiples named. -/
namespace Talmud.FourExemptCategories
open Catalog

def words : List String := ["מתני׳", "אלו", "דברים", "שאין", "להם", "אונאה", "העבדים", "והשטרות", "והקרקעות", "וההקדשות", "אין", "להן", "תשלומי", "כפל", "ולא", "תשלומי", "ארבעה", "וחמשה", "שומר", "חנם", "אינו", "נשבע", "ונושא", "שכר", "אינו", "משלם", "רבי", "שמעון", "אומר"]

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 26).take 3 = ["רבי", "שמעון", "אומר"]) else
  false

theorem textualCase (a b c d : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 6).take 4 = ["העבדים", "והשטרות", "והקרקעות", "וההקדשות"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → a + b + c + d = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (f v : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 14).take 4 = ["ולא", "תשלומי", "ארבעה", "וחמשה"]) ∧
    (f = 4 → v = 5 → v - f = 1 ∧ f + v = 9) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FourExemptCategories
