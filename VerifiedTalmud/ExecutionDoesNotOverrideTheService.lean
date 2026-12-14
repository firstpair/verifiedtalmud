import VerifiedTalmud.Catalog
/-! 35b:11–13. The Temple service overrides Shabbat, and execution does not override Shabbat, so execution does not override the service. The ranks are the order of precedence the argument assumes. An individual’s offering does not override Shabbat, yet by the same argument execution would not override even it. -/
namespace Talmud.ExecutionDoesNotOverrideTheService
open Catalog

def paragraph11 : List String := ["אמר", "אביי", "השתא", "דאמרת", "אין", "רציחה", "דוחה", "את", "השבת", "אין", "רציחה", "דוחה", "את", "העבודה", "מקל", "וחומר", "ומה", "שבת", "שנידחית", "מפני", "העבודה", "אין", "רציחה", "דוחה", "אותה", "עבודה", "שהיא", "דוחה", "את", "השבת", "אינו", "דין", "שלא", "תהא", "רציחה", "דוחה", "אותה"]
def paragraph12 : List String := ["אלא", "הא", "דכתיב", "מעם", "מזבחי", "תקחנו", "למות", "ההוא", "לקרבן", "יחיד", "דלא", "דחי", "שבת"]
def paragraph13 : List String := ["אמר", "רבא", "(אי", "הכי)", "לא", "תהא", "רציחה", "דוחה", "קרבן", "יחיד", "מק\"ו"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev execution : Nat := 0
abbrev shabbat : Nat := 1
abbrev individualOffering : Nat := 1
abbrev service : Nat := 2
abbrev overrides (a b : Nat) : Bool := decide (b < a)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 3 = ["אמר", "אביי", "השתא"]) else
  if p = «rava» then decide ((words.drop 50).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 16).take 9 = ["ומה", "שבת", "שנידחית", "מפני", "העבודה", "אין", "רציחה", "דוחה", "אותה"]) ∧
    (overrides service shabbat = true ∧ overrides execution shabbat = false ∧ overrides execution service = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 54).take 6 = ["לא", "תהא", "רציחה", "דוחה", "קרבן", "יחיד"]) ∧
    (overrides individualOffering shabbat = false ∧ overrides execution individualOffering = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExecutionDoesNotOverrideTheService
