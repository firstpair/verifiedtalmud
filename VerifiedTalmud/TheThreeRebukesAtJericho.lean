import VerifiedTalmud.Catalog
/-! 56a:1. The mishna on 55b starts this group. The new page adds fallen fruit eaten on Shabbat and setting aside a vegetable corner for the poor. The reprimand spans the page division and applies to all three entries in the second group. -/
namespace Talmud.TheThreeRebukesAtJericho
open Catalog

def words : List String := ["ואוכלין", "מתחת", "הנשרים", "בשבת", "ונותנין", "פאה", "לירק", "ומיחו", "בידם", "חכמים:"]

abbrev rebuked784 := ["consecrated branches", "fallen dates on Shabbat", "vegetable corner"]

theorem textualCase  :
    ((words.drop 0).take 7 = ["ואוכלין", "מתחת", "הנשרים", "בשבת", "ונותנין", "פאה", "לירק"]) ∧
    (rebuked784.drop 1 = ["fallen dates on Shabbat","vegetable corner"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 3 = ["ומיחו", "בידם", "חכמים:"]) ∧
    (rebuked784.Nodup ∧ rebuked784.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheThreeRebukesAtJericho
