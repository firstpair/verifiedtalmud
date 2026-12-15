import VerifiedTalmud.Catalog
/-! 33b:8. Read each adjacent pair of directional words as one corner, beginning southeast and ending southwest. Check the east, north and west transitions in the quoted route. -/
namespace Talmud.CornersBeforeTheWineLibation
open Catalog

def words : List String := ["בא", "לו", "להקיף", "את", "המזבח", "מהיכן", "הוא", "מתחיל", "מקרן", "דרומית", "מזרחית", "מזרחית", "צפונית", "צפונית", "מערבית", "מערבית", "דרומית", "נתנו", "לו", "יין", "לנסך"]

abbrev pathCorners := (words.drop 9).take 8

theorem textualCase  :
    ((words.drop 5).take 12 = ["מהיכן", "הוא", "מתחיל", "מקרן", "דרומית", "מזרחית", "מזרחית", "צפונית", "צפונית", "מערבית", "מערבית", "דרומית"]) ∧
    (pathCorners.take 2 = ["דרומית","מזרחית"] ∧ pathCorners.drop 6 = ["מערבית","דרומית"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 10 = ["מזרחית", "צפונית", "צפונית", "מערבית", "מערבית", "דרומית", "נתנו", "לו", "יין", "לנסך"]) ∧
    (pathCorners[1]! = pathCorners[2]! ∧ pathCorners[3]! = pathCorners[4]! ∧ pathCorners[5]! = pathCorners[6]!) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CornersBeforeTheWineLibation
