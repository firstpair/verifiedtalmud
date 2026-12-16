import VerifiedTalmud.Catalog
/-! 85a:22. The narrative describes Rabbi Zeira examining himself every thirty days. Count elapsed days from a test. The singeing of his legs supplies the last two words of the three-word nickname. -/
namespace Talmud.ThirtyDayTestAndEpithet
open Catalog

def words : List String := ["כל", "תלתין", "יומי", "הוה", "בדיק", "נפשיה", "שגר", "תנורא", "סליק", "ויתיב", "בגויה", "ולא", "הוה", "שלטא", "ביה", "נורא", "יומא", "חד", "יהבו", "ביה", "רבנן", "עינא", "ואיחרכו", "שקיה", "וקרו", "ליה", "קטין", "חריך", "שקיה"]

abbrev cycle519 (n : Nat) := 30*n
abbrev epithet519 := words.reverse.take 3

theorem textualCase (n : Nat) :
    ((words.drop 0).take 6 = ["כל", "תלתין", "יומי", "הוה", "בדיק", "נפשיה"]) ∧
    (cycle519 (n+1) = cycle519 n + 30) := by
  refine ⟨by decide, ?_⟩
  unfold cycle519
  omega

theorem consequence  :
    ((words.drop 22).take 7 = ["ואיחרכו", "שקיה", "וקרו", "ליה", "קטין", "חריך", "שקיה"]) ∧
    (epithet519.reverse = ["קטין", "חריך", "שקיה"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThirtyDayTestAndEpithet
