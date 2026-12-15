import VerifiedTalmud.Catalog
/-! 11b:8–9. Fat and fat in one lapse require one offering; fat, blood, piggul and notar require one for each. Kinds are numbered (0 fat, 1 blood, 2 piggul, 3 notar). Two half olive-bulks eaten in one lapse combine to make one liable when they are of one kind, but not when they are of two kinds. The first flag marks one kind, the second one lapse. -/
namespace Talmud.HalfOlivesOfOneKindOrTwo
open Catalog

def paragraph8 : List String := ["אכל", "חלב", "וחלב", "בהעלם", "אחת", "אינו", "חייב", "אלא", "אחת", "אכל", "חלב", "ודם", "ופיגול", "ונותר", "בהעלם", "אחת", "חייב", "על", "כל", "אחת", "ואחת", "זה", "חומר", "במינין", "הרבה", "ממין", "אחד"]
def paragraph9 : List String := ["וחומר", "במין", "אחד", "ממינין", "הרבה", "שאם", "אכל", "כחצי", "זית", "וחזר", "ואכל", "כחצי", "זית", "אחר", "בהעלם", "אחת", "ממין", "אחד", "חייב", "משני", "מינין", "פטור:"]

def words : List String := paragraph8 ++ paragraph9
abbrev sinOfferings (kinds : List Nat) : Nat := kinds.eraseDups.length
abbrev combine (sameKind oneLapse : Bool) : Bool := sameKind && oneLapse

theorem textualCase  :
    ((words.drop 9).take 12 = ["אכל", "חלב", "ודם", "ופיגול", "ונותר", "בהעלם", "אחת", "חייב", "על", "כל", "אחת", "ואחת"]) ∧
    (sinOfferings [0, 0] = 1 ∧ sinOfferings [0, 1, 2, 3] = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    ((words.drop 43).take 6 = ["ממין", "אחד", "חייב", "משני", "מינין", "פטור:"]) ∧
    (combine false l = false ∧ combine true true = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.HalfOlivesOfOneKindOrTwo
