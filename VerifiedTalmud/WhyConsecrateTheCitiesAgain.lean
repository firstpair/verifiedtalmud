import VerifiedTalmud.Catalog
/-! 10a:11. The question challenges the wording of Rabbi Yishmael son of Rabbi Yose’s second report at 10a:10. The test concerns necessity alone. The answer at 10b:1 substitutes listing for a new act of consecration. Compare the two descriptions without deciding whether sanctity persisted. -/
namespace Talmud.WhyConsecrateTheCitiesAgain
open Catalog

def words : List String := ["קידשום"]

def context10ap10 : List String := ["ורמינהו", "אמר", "רבי", "ישמעאל", "ברבי", "יוסי", "וכי", "אלו", "בלבד", "היו", "והלא", "כבר", "נאמר", "(דברים", "ג,", "ד)", "ששים", "עיר", "כל", "חבל", "ארגוב", "וכתיב", "(דברים", "ג,", "ה)", "כל", "אלה", "ערים", "בצורות", "חומה", "גבוהה", "אלא", "למה", "מנו", "חכמים", "את", "אלו", "שכשעלו", "בני", "הגולה", "מצאו", "אלו", "וקידשום"]
abbrev redundant2064 (persists renew : Bool) := persists && renew
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-yose» then decide ((context10ap10.drop 2).take 4 = ["רבי", "ישמעאל", "ברבי", "יוסי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yishmael-b-yose» = true ∧
     (words.drop 0).take 1 = ["קידשום"]) ∧
    (redundant2064 p true = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yishmael-b-yose» = true ∧
     (words.drop 0).take 1 = ["קידשום"]) ∧
    (redundant2064 p true ≠ redundant2064 p false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.WhyConsecrateTheCitiesAgain
