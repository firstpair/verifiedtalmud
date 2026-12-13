import VerifiedTalmud.Catalog
/-! 16a:6. The examples following the report of Rabbi Yoḥanan in the name of Rabbi Yishmael. -/
namespace Talmud.ThreeExtensions
open Catalog

def words : List String := ["התורה", "אמרה", "(ויקרא", "יז,", "יג)", "בעפר", "והלכה", "בכל", "דבר", "התורה", "אמרה", "(במדבר", "ו,", "ה)", "בתער", "והלכה", "בכל", "דבר", "התורה", "אמרה", "(דברים", "כד,", "א)", "ספר", "והלכה", "בכל", "דבר"]

def terms (p q : Person) := if (p,q) = («rabbi-yochanan-b-napacha»,«rabbi-yishmael-b-elisha») then [5,14,23].map (fun i => words[i]!) else []
theorem three : terms «rabbi-yochanan-b-napacha» «rabbi-yishmael-b-elisha» = ["בעפר","בתער","ספר"] ∧ (terms «rabbi-yochanan-b-napacha» «rabbi-yishmael-b-elisha»).Nodup := by decide
theorem refrain : (List.range words.length).filter (fun i => (words.drop i).take 3 == ["והלכה","בכל","דבר"]) =
    [6,15,24] ∧ (terms «rabbi-yochanan-b-napacha» «rabbi-yishmael-b-elisha»).length = 3 := by decide

end Talmud.ThreeExtensions
