import VerifiedTalmud.Catalog
/-! 13b:17–18. The flags mark immersion and sleep. They immerse him and watch him: if he slept he is impure, if not pure. The first flag marks the Rabbis’ view, the second the leather pouch. He would use the pouch; the Rabbis reject it because it warms him, and keep to watching his sleep. He is left unnamed: the catalog has two Rabbi Elazar ben Tzadok entries that cannot yet be told apart. -/
namespace Talmud.ImbecilePriestAndTheLeatherPouch
open Catalog

def paragraph17 : List String := ["תנו", "רבנן", "כהן", "שוטה", "מטבילין", "אותו", "ומאכילין", "אותו", "תרומה", "לערב", "ומשמרין", "אותו", "שלא", "יישן", "ישן", "טמא", "לא", "ישן", "טהור"]
def paragraph18 : List String := ["רבי", "אליעזר", "ברבי", "צדוק", "אומר", "עושין", "לו", "כיס", "של", "עור", "אמרו", "לו", "כל", "שכן", "שמביא", "לידי", "חימום", "אמר", "להן", "לדבריכם", "שוטה", "אין", "לו", "תקנה"]

def words : List String := paragraph17 ++ paragraph18
abbrev pureForTeruma (immersed slept : Bool) : Bool := immersed && !slept
abbrev remedy (rabbisView pouch : Bool) : Bool := if rabbisView then !pouch else pouch

theorem textualCase (i : Bool) :
    ((words.drop 14).take 5 = ["ישן", "טמא", "לא", "ישן", "טהור"]) ∧
    (pureForTeruma true false = true ∧ pureForTeruma i true = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (x : Bool) :
    ((words.drop 24).take 5 = ["עושין", "לו", "כיס", "של", "עור"]) ∧
    (remedy false true = true ∧ remedy true false = true ∧ remedy true true = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.ImbecilePriestAndTheLeatherPouch
