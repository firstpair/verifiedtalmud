import VerifiedTalmud.Catalog
/-! 10b:9–10. The first flag marks that the verbal analogy is used, the second that both verses say “in the wilderness”. As there sacrifices are meant, so here. The analogy rests on a verse of Amos, a prophet. A Torah law is not derived from the words of tradition, so the source is not firm. -/
namespace Talmud.FestivalOfferingHangingByAHair
open Catalog

def paragraph9 : List String := ["אלא", "אתיא", "מדבר", "מדבר", "כתיב", "הכא", "ויחוגו", "לי", "במדבר", "וכתיב", "התם", "(עמוס", "ה,", "כה)", "הזבחים", "ומנחה", "הגשתם", "לי", "במדבר", "מה", "להלן", "זבחים", "אף", "כאן", "זבחים"]
def paragraph10 : List String := ["ומאי", "כהררין", "התלויין", "בשערה", "דברי", "תורה", "מדברי", "קבלה", "לא", "ילפינן:"]

def words : List String := paragraph9 ++ paragraph10
abbrev sacrificesMeant (analogy bothSayWilderness : Bool) : Bool := analogy && bothSayWilderness
abbrev firm (torahVerse prophetVerse : Bool) : Bool := torahVerse && !prophetVerse

theorem textualCase (a w : Bool) :
    ((words.drop 19).take 6 = ["מה", "להלן", "זבחים", "אף", "כאן", "זבחים"]) ∧
    (sacrificesMeant a w = true ↔ a = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases w <;> decide

theorem consequence  :
    ((words.drop 25).take 8 = ["ומאי", "כהררין", "התלויין", "בשערה", "דברי", "תורה", "מדברי", "קבלה"]) ∧
    (firm true false = true ∧ firm false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FestivalOfferingHangingByAHair
