import VerifiedTalmud.Catalog
/-! 98b:15–16. The first flag marks deriving the tables from the Ark, the second a Candelabrum that itself stood north to south. Rabbi Elazar son of Rabbi Shimon derives the tables from the Ark, so they stand north to south. Rabbi is Rabbi Yehuda HaNasi, who derives the outer tables from the outer Candelabrum, which in his view stood east to west. He holds that the Candelabrum too stood north to south, so deriving from it gives the same placement. -/
namespace Talmud.TablesFromTheArkOrTheCandelabrum
open Catalog

def paragraph15 : List String := ["ור'", "אלעזר", "בר'", "שמעון", "מאי", "טעמא", "גמר", "מארון", "מה", "ארון", "צפון", "ודרום", "אף", "הני", "נמי", "צפון", "ודרום", "ורבי", "נמי", "ליגמר", "מארון", "דנין", "חוץ", "מחוץ", "ואין", "דנין", "חוץ", "מבפנים"]
def paragraph16 : List String := ["ור'", "אלעזר", "בר'", "שמעון", "ליגמר", "ממנורה", "אמר", "לך", "מנורה", "גופה", "צפון", "ודרום", "הוה", "מנחה"]

def words : List String := paragraph15 ++ paragraph16
abbrev tablesNorthSouth (fromArk candelabrumNorthSouth : Bool) : Bool := fromArk || candelabrumNorthSouth

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 1).take 3 = ["אלעזר", "בר'", "שמעון"]) else
  if p = «rabi» then decide ((words.drop 17).take 1 = ["ורבי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 6).take 11 = ["גמר", "מארון", "מה", "ארון", "צפון", "ודרום", "אף", "הני", "נמי", "צפון", "ודרום"]) ∧
    (tablesNorthSouth true c = true ∧ tablesNorthSouth false false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 34).take 8 = ["אמר", "לך", "מנורה", "גופה", "צפון", "ודרום", "הוה", "מנחה"]) ∧
    (tablesNorthSouth f true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TablesFromTheArkOrTheCandelabrum
