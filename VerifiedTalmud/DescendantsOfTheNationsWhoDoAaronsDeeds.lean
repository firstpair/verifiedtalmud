import VerifiedTalmud.Catalog
/-! 71b:2–3. The first flag says the sages were passing, the second that the High Priest was there. The crowd escorting the High Priest left him and walked after Shemaya and Avtalyon. The first flag says a man does the deeds of Aaron, the second that he descends from Aaron. They answered that those who do Aaron’s deeds may come in peace, and a son of Aaron who does not may not; lineage does not decide it. -/
namespace Talmud.DescendantsOfTheNationsWhoDoAaronsDeeds
open Catalog

def paragraph2 : List String := ["ויום", "טוב", "היה", "עושה", "לאוהביו", "ת\"ר", "מעשה", "בכהן", "גדול", "אחד", "שיצא", "מבית", "המקדש", "והוו", "אזלי", "כולי", "עלמא", "בתריה", "כיון", "דחזיונהו", "לשמעיה", "ואבטליון", "שבקוהו", "לדידיה", "ואזלי", "בתר", "שמעיה", "ואבטליון"]
def paragraph3 : List String := ["לסוף", "אתו", "שמעיה", "ואבטליון", "לאיפטורי", "מיניה", "דכהן", "גדול", "אמר", "להן", "ייתון", "בני", "עממין", "לשלם", "אמרו", "ליה", "ייתון", "בני", "עממין", "לשלם", "דעבדין", "עובדא", "דאהרן", "ולא", "ייתי", "בר", "אהרן", "לשלם", "דלא", "עביד", "עובדא", "דאהרן"]

def words : List String := paragraph2 ++ paragraph3
abbrev welcome (doesAaronsDeeds : Bool) (descendsFromAaron : Bool) : Bool := doesAaronsDeeds
abbrev leader (sagesPassing priestPresent : Bool) : String := if sagesPassing then "Shemaya and Avtalyon" else if priestPresent then "the High Priest" else "none"

def inPassage (p : Person) : Bool :=
  if p = «shemaya-the-teacher» then decide ((words.drop 20).take 2 = ["לשמעיה", "ואבטליון"]) else
  if p = «avtalyon» then decide ((words.drop 21).take 2 = ["ואבטליון", "שבקוהו"]) else
  if p = «aaron» then decide ((words.drop 48).take 3 = ["דעבדין", "עובדא", "דאהרן"]) else
  false

theorem textualCase  :
    (inPassage «shemaya-the-teacher» = true ∧
     inPassage «avtalyon» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 22).take 6 = ["שבקוהו", "לדידיה", "ואזלי", "בתר", "שמעיה", "ואבטליון"]) ∧
    (leader true true = "Shemaya and Avtalyon" ∧ leader false true = "the High Priest") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d a : Bool) :
    (inPassage «shemaya-the-teacher» = true ∧
     inPassage «avtalyon» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 44).take 12 = ["ייתון", "בני", "עממין", "לשלם", "דעבדין", "עובדא", "דאהרן", "ולא", "ייתי", "בר", "אהרן", "לשלם"]) ∧
    (welcome d a = d ∧ welcome true false = true ∧ welcome false true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases a <;> decide

end Talmud.DescendantsOfTheNationsWhoDoAaronsDeeds
