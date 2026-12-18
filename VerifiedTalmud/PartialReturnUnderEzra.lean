import VerifiedTalmud.Catalog
/-! 25b:1. Rav Huna son of Rav Yehoshua applies the baraita at 25a:10–11 to Ezra’s return. Count those still absent separately. This tests the Torah-level entry condition for halla. Contrast collective entry with a rule triggered by any return. The passage denies complete return without supplying a population count. -/
namespace Talmud.PartialReturnUnderEzra
open Catalog

def words : List String := ["לאו", "כולהו", "סלוק"]

def context25ap10 : List String := ["וכדאשכחינהו", "רב", "הונא", "בריה", "דרב", "יהושע", "לרבנן", "דאמר", "רב", "הונא", "בריה", "דרב", "יהושע", "אשכחתינהו", "לרבנן", "בבי", "רב", "דיתבי", "וקאמרי", "אפילו", "למאן", "דאמר", "תרומה", "בזמן", "הזה", "דרבנן", "חלה", "דאורייתא", "שהרי", "ז'", "שכיבשו", "וז'", "שחילקו", "נתחייבו", "בחלה", "ולא", "נתחייבו", "בתרומה"]
def context25ap11 : List String := ["ואמינא", "להו", "אנא", "אדרבה", "אפילו", "למ\"ד", "תרומה", "בזמן", "הזה", "דאורייתא", "חלה", "דרבנן", "דתניא", "(במדבר", "טו,", "יח)", "בבואכם", "אל", "הארץ", "אי", "בבואכם", "יכול", "משנכנסו", "לה", "שנים", "ושלשה", "מרגלים", "ת\"ל", "בבואכם", "בביאת", "כולכם", "אמרתי", "ולא", "בביאת", "מקצתכם", "וכי", "אסקינהו", "עזרא"]
abbrev entry2141 (arrived remaining : Nat) := arrived = arrived + remaining
def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((context25ap10.drop 1).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) else
  if p = «ezra» then decide ((context25ap11.drop 37).take 1 = ["עזרא"]) else
  false

theorem textualCase (a r : Nat) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «ezra» = true ∧
     (words.drop 0).take 3 = ["לאו", "כולהו", "סלוק"]) ∧
    (¬ entry2141 a r ↔ 0 < r) := by
  refine ⟨by decide, ?_⟩
  unfold entry2141
  omega

theorem consequence (a r : Nat) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «ezra» = true ∧
     (words.drop 0).take 3 = ["לאו", "כולהו", "סלוק"]) ∧
    ((0 < a ∧ ¬ entry2141 a r) ↔ 0 < a ∧ 0 < r) := by
  refine ⟨by decide, ?_⟩
  unfold entry2141
  omega

end Talmud.PartialReturnUnderEzra
