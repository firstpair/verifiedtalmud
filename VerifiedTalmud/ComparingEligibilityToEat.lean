import VerifiedTalmud.Catalog
import VerifiedTalmud.SaleRedemptionAndSharingTheMeat
/-! 33a:3. For the two figures in the objection compare only the stated advantages. Exceptional public service favors the impure priest, whereas eating lesser offerings favors the non-priest. Changing the test reverses the result. The argument about eating lesser offerings addresses the Israelite non-priest. Import the preceding invitation rule. The comparison with gazelle and hart is the additional step for a gentile. -/
namespace Talmud.ComparingEligibilityToEat
open Catalog

def words : List String := ["וב\"ה", "אטו", "בעבודה", "קאמר", "באכילה", "קאמרינן", "אכילת", "זר", "עדיף"]
def context33ap4 : List String := ["ורבי", "עקיבא", "מתיר", "ואפי'", "עובדי", "כוכבים", "מ\"ט", "דרבי", "עקיבא", "(דברים", "טו,", "כב)", "כצבי", "וכאיל", "מה", "צבי", "ואיל", "מותר", "לעובדי", "כוכבים", "אף", "פסולין", "מותר", "לעובדי", "כוכבים"]
def context33ap1 : List String := ["ובית", "הלל", "הני", "מילי", "תם", "אבל", "בעל", "מום", "כתיב", "(דברים", "טו,", "כב)", "הטמא", "והטהור", "יחדיו", "יאכלנו", "ומה", "טמא", "שאינו", "אוכל", "בקדשים", "קלים", "אוכל", "בבכור", "זר", "שאוכל", "בקדשים", "קלים", "אינו", "דין", "שיאכל", "בבכור"]
def context33ap2 : List String := ["איכא", "למיפרך", "מה", "לטמא", "שכן", "הותר", "מכללו", "בעבודת", "צבור"]


def advantage (service nonPriest : Bool) := service != nonPriest

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((context33ap4.drop 0).take 2 = ["ורבי", "עקיבא"]) else
  false

theorem axis (outsider : Bool) :
    ((context33ap1.drop 24).take 4 = ["זר", "שאוכל", "בקדשים", "קלים"] ∧
     (context33ap2.drop 4).take 5 = ["שכן", "הותר", "מכללו", "בעבודת", "צבור"] ∧
     (words.drop 1).take 5 = ["אטו", "בעבודה", "קאמר", "באכילה", "קאמרינן"]) ∧
    (advantage true outsider ≠ advantage false outsider ∧ advantage false outsider = outsider) := by
  refine ⟨by decide, ?_⟩
  cases outsider <;> decide

theorem eating (extended : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (context33ap4.drop 14).take 6 = ["מה", "צבי", "ואיל", "מותר", "לעובדי", "כוכבים"] ∧
     (words.drop 6).take 3 = ["אכילת", "זר", "עדיף"]) ∧
    (SaleRedemptionAndSharingTheMeat.invited false true extended true = extended ∧ SaleRedemptionAndSharingTheMeat.invited false true extended false = advantage false true) := by
  refine ⟨by decide, ?_⟩
  cases extended <;> decide

end Talmud.ComparingEligibilityToEat
