import VerifiedTalmud.Catalog
/-! 16a:14. Like immersing while holding a creeping thing: no amount of water helps. Flag: he holds it; the number is seahs of water. Rav Adda bar Ahava is left unnamed, since the catalog has identical (i)/(ii) entries. Immersion in forty seahs then purifies at once; less than forty does not. -/
namespace Talmud.ConfessingWhileHoldingTheCreepingThing
open Catalog

def words : List String := ["אמר", "רב", "אדא", "בר", "אהבה", "אדם", "שיש", "בידו", "עבירה", "ומתודה", "ואינו", "חוזר", "בה", "למה", "הוא", "דומה", "לאדם", "שתופס", "שרץ", "בידו", "שאפי'", "טובל", "בכל", "מימות", "שבעולם", "לא", "עלתה", "לו", "טבילה", "זרקו", "מידו", "כיון", "שטבל", "בארבעים", "סאה", "מיד", "עלתה", "לו", "טבילה"]

abbrev immersionValid (holdsSheretz : Bool) (seahs : Nat) : Bool := !holdsSheretz && decide (seahs ≥ 40)

theorem textualCase  :
    ((words.drop 16).take 4 = ["לאדם", "שתופס", "שרץ", "בידו"]) ∧
    (immersionValid true 1000 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 29).take 10 = ["זרקו", "מידו", "כיון", "שטבל", "בארבעים", "סאה", "מיד", "עלתה", "לו", "טבילה"]) ∧
    (immersionValid false 40 = true ∧ immersionValid false 39 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConfessingWhileHoldingTheCreepingThing
