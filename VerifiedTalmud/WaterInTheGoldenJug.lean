import VerifiedTalmud.Catalog
/-! 13b:2–3. The first flag marks water already placed in the service flask, the second that someone benefited from it. In the golden jug, which is not a service vessel, there is no misuse; once in the flask there is. The first flag marks the elders’ practice reported by Rabbi Elazar ben Rabbi Tzadok, the second use in a lulav. The anonymous mishna forbids benefit. Rabbi Elazar ben Rabbi Tzadok is left unnamed: the catalog has two identical entries for him. -/
namespace Talmud.WaterInTheGoldenJug
open Catalog

def paragraph2 : List String := ["המים", "שבכד", "של", "זהב", "לא", "נהנין", "ולא", "מועלין", "נתנן", "בצלוחית", "מועלין", "בהן"]
def paragraph3 : List String := ["ערבה", "לא", "נהנין", "ולא", "מועלין", "ר\"א", "ברבי", "צדוק", "אומר", "נוהגין", "היו", "הזקנים", "שנהנים", "ממנו", "בלולביהן"]

def words : List String := paragraph2 ++ paragraph3
abbrev liableMeilah (inServiceVessel benefited : Bool) : Bool := inServiceVessel && benefited
abbrev mayUseWillow (eldersPractice forLulav : Bool) : Bool := eldersPractice && forLulav

theorem textualCase (b : Bool) :
    ((words.drop 8).take 4 = ["נתנן", "בצלוחית", "מועלין", "בהן"]) ∧
    (liableMeilah true true = true ∧ liableMeilah false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (l : Bool) :
    ((words.drop 21).take 6 = ["נוהגין", "היו", "הזקנים", "שנהנים", "ממנו", "בלולביהן"]) ∧
    (mayUseWillow true true = true ∧ mayUseWillow false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.WaterInTheGoldenJug
