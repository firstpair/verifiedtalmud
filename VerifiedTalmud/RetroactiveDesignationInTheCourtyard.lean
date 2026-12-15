import VerifiedTalmud.Catalog
/-! 51b:20. The first flag marks the principle of retroactive designation, the second each partner entering his own share. With it, each entered his own part. Rabbi Eliezer ben Ya’akov holds so; he is left unnamed because the catalog has two identical entries for him. Without retroactive designation no partner entered only his own part. -/
namespace Talmud.RetroactiveDesignationInTheCourtyard
open Catalog

def words : List String := ["במאי", "קמיפלגי", "ר\"א", "בן", "יעקב", "סבר", "יש", "ברירה", "האי", "לדנפשיה", "עייל", "והאי", "לדנפשיה", "עייל", "ורבנן", "סברי", "אין", "ברירה"]

abbrev eachLiableOnlyForOwn (retroactive ownPart : Bool) : Bool := retroactive && ownPart

theorem textualCase (o : Bool) :
    ((words.drop 8).take 6 = ["האי", "לדנפשיה", "עייל", "והאי", "לדנפשיה", "עייל"]) ∧
    (eachLiableOnlyForOwn true o = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    ((words.drop 14).take 4 = ["ורבנן", "סברי", "אין", "ברירה"]) ∧
    (eachLiableOnlyForOwn false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.RetroactiveDesignationInTheCourtyard
