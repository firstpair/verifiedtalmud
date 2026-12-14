import VerifiedTalmud.Catalog
/-! 7a:3–4. The baraita lists months, leap years and the shekel contribution. Some add house rentals. It is taken on the tenth and kept until the fourteenth of the first month. -/
namespace Talmud.FirstOfNisanNewYear
open Catalog

def paragraph3 : List String := ["ת\"ר", "באחד", "בניסן", "ראש", "השנה", "לחדשים", "ולעיבורין", "ולתרומת", "שקלים", "וי\"א", "אף", "לשכירות", "בתים"]
def paragraph4 : List String := ["לחדשים", "מנלן", "דכתיב", "(שמות", "יב,", "ב)", "החדש", "הזה", "לכם", "ראש", "חדשים", "ראשון", "הוא", "לכם", "לחדשי", "השנה", "דברו", "אל", "כל", "עדת", "ישראל", "לאמר", "בעשור", "לחדש", "הזה", "ויקחו", "להם", "איש", "שה", "לבית", "אבות", "שה", "לבית", "והיה", "לכם", "למשמרת", "עד", "ארבעה", "עשר", "יום", "לחדש", "הזה", "ושחטו", "אותו", "וגו'", "וכתיב", "(דברים", "טז,", "א)", "שמור", "את", "חדש", "האביב", "איזהו", "חדש", "שיש", "בו", "אביב", "הוי", "אומר", "זה", "ניסן", "וקרי", "ליה", "ראשון"]

def words : List String := paragraph3 ++ paragraph4


theorem textualCase (a : Nat) :
    ((words.drop 3).take 6 = ["ראש", "השנה", "לחדשים", "ולעיבורין", "ולתרומת", "שקלים"]) ∧
    (a = 3 → a + 1 = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (taken slaughtered : Nat) :
    ((words.drop 49).take 6 = ["עד", "ארבעה", "עשר", "יום", "לחדש", "הזה"]) ∧
    (taken = 10 → slaughtered = 14 → slaughtered - taken = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FirstOfNisanNewYear
