import VerifiedTalmud.Catalog
/-! 79a:14. The flags represent impurity among the people, priests and vessels. The first two distributions lead to a single communal service in impurity. The final case adds the vessels-only configuration. This check is limited to the three distributions actually listed. -/
namespace Talmud.ACommunityAndItsServiceVessels
open Catalog

def words : List String := ["גמ׳", "ת\"ר", "הרי", "שהיו", "ישראל", "טמאין", "וכהנים", "וכלי", "שרת", "טהורין", "או", "שהיו", "ישראל", "טהורין", "וכהנים", "וכלי", "שרת", "טמאין", "ואפילו", "ישראל", "וכהנים", "טהורין", "וכלי", "שרת", "טמאין", "יעשו", "בטומאה", "שאין", "קרבן", "ציבור", "חלוק"]

abbrev listedCases := [(true,false,false),(false,true,true),(false,false,true)]
abbrev proceed (c : Bool × Bool × Bool) := c.1 || c.2.1 || c.2.2

theorem textualCase  :
    ((words.drop 4).take 6 = ["ישראל", "טמאין", "וכהנים", "וכלי", "שרת", "טהורין"] ∧
     (words.drop 12).take 6 = ["ישראל", "טהורין", "וכהנים", "וכלי", "שרת", "טמאין"]) ∧
    ((listedCases.take 2).map proceed = [true,true]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 7 = ["ואפילו", "ישראל", "וכהנים", "טהורין", "וכלי", "שרת", "טמאין"] ∧
     (words.drop 27).take 4 = ["שאין", "קרבן", "ציבור", "חלוק"]) ∧
    (listedCases.getLast? = some (false,false,true) ∧ listedCases.all proceed = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ACommunityAndItsServiceVessels
