import VerifiedTalmud.Catalog
/-! 40a:14–15. The first flag marks that the admitted part is of the same kind as the claim, the second a partial admission. Wheat and barley are different kinds, so he is exempt. Rabban Gamliel (ר״ג) is left unnamed. The first flag marks that the denied part is land, the second that the admitted part is land. No oath is taken over land, so he is exempt either way. -/
namespace Talmud.WheatAndBarleyVesselsAndLand
open Catalog

def paragraph14 : List String := ["לא", "הוא", "הדין", "דאפי'", "חטין", "ושעורין", "נמי", "פטור", "והאי", "דקמיפלגי", "בחטין", "להודיעך", "כחו", "דר\"ג"]
def paragraph15 : List String := ["ת\"ש", "טענו", "כלים", "וקרקעות", "הודה", "בכלים", "וכפר", "בקרקעות", "בקרקעות", "וכפר", "בכלים", "פטור"]

def words : List String := paragraph14 ++ paragraph15
abbrev oathLiable (sameKind admitsPart : Bool) : Bool := sameKind && admitsPart
abbrev exemptLand (deniedIsLand admittedIsLand : Bool) : Bool := deniedIsLand || admittedIsLand

theorem textualCase (a : Bool) :
    ((words.drop 4).take 4 = ["חטין", "ושעורין", "נמי", "פטור"]) ∧
    (oathLiable false a = false ∧ oathLiable true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a d : Bool) :
    ((words.drop 18).take 4 = ["הודה", "בכלים", "וכפר", "בקרקעות"]) ∧
    (exemptLand true a = true ∧ exemptLand d true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases d <;> decide

end Talmud.WheatAndBarleyVesselsAndLand
