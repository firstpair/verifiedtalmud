import VerifiedTalmud.Catalog
/-! 46a:22–23. For the Rabbis the father brings proofs of her fitness, witnesses against the husband’s witnesses. Rabbi Eliezer ben Ya’akov is left unnamed: the catalog has identical (i)/(ii) entries. The first flag marks the Rabbis’ view, the second witnesses at hand. It fits Rabbi Eliezer ben Ya’akov’s literal reading: the cloth itself is shown. -/
namespace Talmud.TokensOrFitnessOfTheTokens
open Catalog

def paragraph22 : List String := ["בשלמא", "לרבי", "אליעזר", "בן", "יעקב", "היינו", "דכתיב", "ואלה", "בתולי", "בתי", "אלא", "לרבנן", "מאי", "ואלה", "בתולי", "בתי", "ואלה", "כשרי", "בתולי", "בתי"]
def paragraph23 : List String := ["בשלמא", "לר\"א", "בן", "יעקב", "היינו", "דכתיב", "ופרשו", "השמלה", "אלא", "לרבנן", "מאי", "ופרשו", "השמלה"]

def words : List String := paragraph22 ++ paragraph23
abbrev fatherProof (rabbisView hasWitnesses : Bool) : String := if rabbisView && hasWitnesses then "counter-witnesses" else "cloth"

theorem textualCase  :
    ((words.drop 16).take 4 = ["ואלה", "כשרי", "בתולי", "בתי"]) ∧
    (fatherProof true true = "counter-witnesses") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    ((words.drop 24).take 4 = ["היינו", "דכתיב", "ופרשו", "השמלה"]) ∧
    (fatherProof false w = "cloth") := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.TokensOrFitnessOfTheTokens
