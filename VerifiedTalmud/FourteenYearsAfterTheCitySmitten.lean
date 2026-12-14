import VerifiedTalmud.Catalog
/-! 118b:18–19. The sugya reckons seven years of conquest and seven of division; the fourteen years of Ezekiel 40:1 fit only if the count of Sabbatical and Jubilee years began after them. The baraita gives fifty-seven years in all; the Gemara divides them as thirteen in Nov and forty-four in Gibeon, a division assumed here from the continuation. -/
namespace Talmud.FourteenYearsAfterTheCitySmitten
open Catalog

def paragraph18 : List String := ["ואיבעית", "אימא", "מדלא", "משכחת", "לה", "(יחזקאל", "מ,", "א)", "בארבע", "עשרה", "שנה", "אחר", "אשר", "הוכתה", "העיר:"]
def paragraph19 : List String := ["אהל", "מועד", "שבנוב", "וגבעון", "חמשים", "ושבע", "מנ\"ל", "דכתיב", "(שמואל", "א", "ד,", "יח)", "ויהי", "כהזכירו", "את", "ארון", "האלהים"]

def words : List String := paragraph18 ++ paragraph19
abbrev settlement (conquest division : Nat) : Nat := conquest + division
abbrev tabernacleYears (nov gibeon : Nat) : Nat := nov + gibeon

theorem textualCase  :
    ((words.drop 8).take 7 = ["בארבע", "עשרה", "שנה", "אחר", "אשר", "הוכתה", "העיר:"]) ∧
    (settlement 7 7 = 14) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 6 = ["אהל", "מועד", "שבנוב", "וגבעון", "חמשים", "ושבע"]) ∧
    (tabernacleYears 13 44 = 57) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourteenYearsAfterTheCitySmitten
