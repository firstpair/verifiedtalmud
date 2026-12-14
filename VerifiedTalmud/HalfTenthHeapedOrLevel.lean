import VerifiedTalmud.Catalog
/-! 87b:9–12. Rabbi Meir counts a tenth and a half-tenth; the Rabbis count one tenth only. One for Rabbi Meir himself and one for the Rabbis. -/
namespace Talmud.HalfTenthHeapedOrLevel
open Catalog

def paragraph9 : List String := ["בעא", "מיניה", "רמי", "בר", "חמא", "מרב", "חסדא", "חצי", "עשרון", "לרבי", "מאיר", "גדוש", "היה", "או", "מחוק", "היה"]
def paragraph10 : List String := ["(סימן:", "חצ\"י", "חבית\"י", "שלח\"ן)"]
def paragraph11 : List String := ["ותיבעי", "לך", "לרבנן", "לרבנן", "עשרון", "גופיה", "קא", "מיבעיא", "להו", "גדוש", "היה", "או", "מחוק", "היה"]
def paragraph12 : List String := ["אמר", "ליה", "מדר'", "מאיר", "נשמע", "לרבי", "מאיר", "ומדרבי", "מאיר", "נשמע", "לרבנן"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
abbrev measures (meir : Bool) : Nat := if meir then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 2).take 3 = ["רמי", "בר", "חמא"]) else
  if p = «rav-chisda» then decide ((words.drop 5).take 2 = ["מרב", "חסדא"]) else
  if p = «rabbi-meir» then decide ((words.drop 10).take 1 = ["מאיר"]) else
  false

theorem textualCase (m r : Nat) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 7).take 9 = ["חצי", "עשרון", "לרבי", "מאיר", "גדוש", "היה", "או", "מחוק", "היה"]) ∧
    (m = measures true → r = measures false → m = r + 1) := by
  refine ⟨by decide, ?_⟩
  intro h1 h2
  subst h1 h2
  decide

theorem consequence (a b : Nat) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 36).take 9 = ["מדר'", "מאיר", "נשמע", "לרבי", "מאיר", "ומדרבי", "מאיר", "נשמע", "לרבנן"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.HalfTenthHeapedOrLevel
