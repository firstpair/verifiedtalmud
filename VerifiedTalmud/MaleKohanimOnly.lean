import VerifiedTalmud.Catalog
/-! 97b:10–12. Males. Tannaim. -/
namespace Talmud.MaleKohanimOnly
open Catalog

def paragraph10 : List String := ["מנחה", "מה", "מנחה", "אינה", "נאכלת", "אלא", "לזכרי", "כהונה", "אף", "כל", "אינם", "נאכלין", "אלא", "לזכרי", "כהונה", "מאי", "היא", "אי", "חטאת", "ואשם", "בהדיא", "כתיב", "בהו", "(ויקרא", "ז,", "ו)", "כל", "זכר", "בכהנים", "יאכלנו"]
def paragraph11 : List String := ["ואי", "שלמי", "ציבור", "מריבוייא", "דקרא", "אתי", "(במדבר", "יח,", "י)", "בקדש", "הקדשים", "תאכלנו", "כל", "זכר", "יאכל", "אותו", "לימד", "על", "שלמי", "ציבור", "שאינן", "נאכלין", "אלא", "לזכרי", "כהונה"]
def paragraph12 : List String := ["תנאי", "היא"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev males5088 : Bool := true

theorem textualCase  :
    ((words.drop 8).take 7 = ["אף", "כל", "אינם", "נאכלין", "אלא", "לזכרי", "כהונה"]) ∧
    (males5088 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 55).take 2 = ["תנאי", "היא"]) ∧
    (males5088 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MaleKohanimOnly
