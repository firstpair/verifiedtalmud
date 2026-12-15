import VerifiedTalmud.Catalog
/-! 41a:8–9. Treat verbal designation at acquisition or performance as timely. Model the proposed extension to the goat before the verse answers it. A true lot means the lot designates this goat as the sin offering. -/
namespace Talmud.RavaOnNamingAndTheLottery
open Catalog

def paragraph8 : List String := ["אמר", "רבא", "הכי", "קאמר", "מה", "במקום", "שלא", "קידש", "הגורל", "ואפילו", "בשעת", "לקיחה", "ואפילו", "בשעת", "עשייה", "קידש", "השם", "בשעת", "לקיחה", "ובשעת", "עשייה", "מקום", "שקידש", "הגורל", "שלא", "בשעת", "לקיחה", "ושלא", "בשעת", "עשייה", "אינו", "דין", "שיקדש", "השם", "בשעת", "לקיחה", "ובשעת", "עשייה"]
def paragraph9 : List String := ["ת\"ל", "ועשהו", "חטאת", "הגורל", "עושה", "חטאת", "ואין", "השם", "עושה", "חטאת"]

def words : List String := paragraph8 ++ paragraph9
abbrev suggested (lot timelyName : Bool) := lot || timelyName
abbrev concluded (lot : Bool) := lot

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 4 = ["אמר", "רבא", "הכי", "קאמר"] ∧
     (words.drop 15).take 6 = ["קידש", "השם", "בשעת", "לקיחה", "ובשעת", "עשייה"] ∧
     (words.drop 30).take 8 = ["אינו", "דין", "שיקדש", "השם", "בשעת", "לקיחה", "ובשעת", "עשייה"]) ∧
    (suggested false n = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (l n : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 41).take 7 = ["הגורל", "עושה", "חטאת", "ואין", "השם", "עושה", "חטאת"]) ∧
    (suggested l n ≠ concluded l ↔ l = false ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases n <;> decide

end Talmud.RavaOnNamingAndTheLottery
