import VerifiedTalmud.Catalog
/-! 117b:1. The first field gives the role claimed by Rabbi Yoḥanan. The serpent does not open at either of the first two requests. The speaker finally describes himself as a disciple and Rav Kahana as the teacher. -/
namespace Talmud.ThreeRequestsAtTheCave
open Catalog

def words : List String := ["הדרא", "ליה", "עכנא", "א\"ל", "עכנא", "עכנא", "פתח", "פומיך", "ויכנס", "הרב", "אצל", "תלמיד", "ולא", "פתח", "יכנס", "חבר", "אצל", "חבר", "ולא", "פתח", "יכנס", "תלמיד", "אצל", "הרב", "פתח", "ליה", "בעא", "רחמי", "ואוקמיה"]

abbrev requests123 := [("teacher",false),("colleague",false),("disciple",true)]

theorem textualCase  :
    ((words.drop 8).take 6 = ["ויכנס", "הרב", "אצל", "תלמיד", "ולא", "פתח"] ∧
     (words.drop 14).take 6 = ["יכנס", "חבר", "אצל", "חבר", "ולא", "פתח"]) ∧
    ((requests123.take 2).map Prod.snd = [false,false]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 6 = ["יכנס", "תלמיד", "אצל", "הרב", "פתח", "ליה"]) ∧
    ((requests123.filter Prod.snd).map Prod.fst = ["disciple"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeRequestsAtTheCave
