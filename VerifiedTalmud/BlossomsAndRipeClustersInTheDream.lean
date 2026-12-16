import VerifiedTalmud.Catalog
/-! 92a:12. The first exposition makes the time of redemption Israel’s. The citation from Isaiah follows this interpretation. The formula announcing arrival recurs, now with Egypt and the cup of fury in the second clause. -/
namespace Talmud.BlossomsAndRipeClustersInTheDream
open Catalog

def words : List String := ["עלתה", "נצה", "הגיע", "זמנן", "של", "ישראל", "ליגאל", "וכן", "הוא", "אומר", "(ישעיהו", "סג,", "ג)", "ויז", "נצחם", "על", "בגדי", "וכל", "מלבושי", "אגאלתי", "הבשילו", "אשכלותיה", "ענבים", "הגיע", "זמנה", "של", "מצרים", "לשתות", "כוס", "התרעלה"]

abbrev first164 := (words.drop 2).take 5
abbrev last164 := words.drop 23

def inPassage (p : Person) : Bool :=
  if p = «isaiah» then decide ((words.drop 10).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase  :
    (inPassage «isaiah» = true ∧
     (words.drop 0).take 7 = ["עלתה", "נצה", "הגיע", "זמנן", "של", "ישראל", "ליגאל"] ∧
     (words.drop 13).take 4 = ["ויז", "נצחם", "על", "בגדי"]) ∧
    (first164 = ["הגיע","זמנן","של","ישראל","ליגאל"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «isaiah» = true ∧
     (words.drop 20).take 10 = ["הבשילו", "אשכלותיה", "ענבים", "הגיע", "זמנה", "של", "מצרים", "לשתות", "כוס", "התרעלה"]) ∧
    (last164 = ["הגיע","זמנה","של","מצרים","לשתות","כוס","התרעלה"] ∧ (words.filter (· == "הגיע")).length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BlossomsAndRipeClustersInTheDream
