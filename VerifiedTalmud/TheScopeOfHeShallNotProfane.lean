import VerifiedTalmud.Catalog
/-! 60a:8. The verse enumerates four classes before the collective reference to these. Rabbi Eliezer ben Ya’akov includes the separate virginity condition in the scope of the profanation clause. Compare that interpretation with the initial list alone. -/
namespace Talmud.TheScopeOfHeShallNotProfane
open Catalog

def words : List String := ["מ\"ט", "דראב\"י", "דכתיב", "(ויקרא", "כא,", "יד)", "אלמנה", "וגרושה", "וחללה", "זונה", "את", "אלה", "לא", "יקח", "כי", "אם", "בתולה", "וגו'", "וכתיב", "ולא", "יחלל", "זרעו", "בעמיו", "אכולהו"]

abbrev classes315 := (words.drop 6).take 4
abbrev scope315 (listed nonVirgin : Bool) := listed || nonVirgin

theorem textualCase  :
    ((words.drop 6).take 4 = ["אלמנה", "וגרושה", "וחללה", "זונה"] ∧
     (words.drop 10).take 4 = ["את", "אלה", "לא", "יקח"]) ∧
    (classes315 = ["אלמנה","וגרושה","וחללה","זונה"] ∧ classes315.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l v : Bool) :
    ((words.drop 14).take 3 = ["כי", "אם", "בתולה"] ∧
     (words.drop 19).take 5 = ["ולא", "יחלל", "זרעו", "בעמיו", "אכולהו"]) ∧
    (scope315 l v ≠ l ↔ l = false ∧ v = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases v <;> decide

end Talmud.TheScopeOfHeShallNotProfane
