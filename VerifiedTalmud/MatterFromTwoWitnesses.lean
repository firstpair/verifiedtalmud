import VerifiedTalmud.Catalog
/-! 90a:7–8. Two witnesses. Asked. -/
namespace Talmud.MatterFromTwoWitnesses
open Catalog

def paragraph7 : List String := ["וב\"ש", "האי", "דבר", "מאי", "עבדי", "ליה", "נאמר", "כאן", "דבר", "ונאמר", "להלן", "דבר", "(דברים", "יט,", "טו)", "על", "פי", "שני", "עדים", "או", "על", "פי", "שלשה", "עדים", "יקום", "דבר", "מה", "להלן", "בשני", "עדים", "אף", "כאן", "בשני", "עדים"]
def paragraph8 : List String := ["וב\"ה", "מי", "כתיב", "ערוה", "בדבר", "וב\"ש", "מי", "כתיב", "או", "ערוה", "או", "דבר"]

def words : List String := paragraph7 ++ paragraph8
abbrev witnesses4852 : Nat := 2

theorem textualCase  :
    ((words.drop 26).take 8 = ["מה", "להלן", "בשני", "עדים", "אף", "כאן", "בשני", "עדים"]) ∧
    (witnesses4852 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 34).take 5 = ["וב\"ה", "מי", "כתיב", "ערוה", "בדבר"]) ∧
    (witnesses4852 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MatterFromTwoWitnesses
