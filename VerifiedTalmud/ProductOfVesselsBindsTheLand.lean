import VerifiedTalmud.Catalog
/-! 4b:13–14. The first flag says the defendant admitted part of the vessels, the second that the claim includes land. Then the oath extends to the land. Movable property binds land to an oath: without an admission about the vessels there is no oath to extend. -/
namespace Talmud.ProductOfVesselsBindsTheLand
open Catalog

def paragraph13 : List String := ["לא", "לעולם", "אימא", "לך", "כלים", "וכלים", "נמי", "פטור", "והא", "דקתני", "כלים", "וקרקעות", "הא", "קמ\"ל", "הודה", "במקצת", "כלים", "חייב", "אף", "על", "הקרקעות"]
def paragraph14 : List String := ["מאי", "קמ\"ל", "זוקקין", "תנינא", "זוקקין", "הנכסים", "שאין", "להן", "אחריות", "את", "הנכסים", "שיש", "להן", "אחריות", "לישבע", "עליהם"]

def words : List String := paragraph13 ++ paragraph14
abbrev oathExtendsToLand (admitsPartOfVessels claimIncludesLand : Bool) : Bool := admitsPartOfVessels && claimIncludesLand

theorem textualCase (x : Bool) :
    ((words.drop 14).take 7 = ["הודה", "במקצת", "כלים", "חייב", "אף", "על", "הקרקעות"]) ∧
    (oathExtendsToLand true true = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (l : Bool) :
    ((words.drop 25).take 5 = ["זוקקין", "הנכסים", "שאין", "להן", "אחריות"]) ∧
    (oathExtendsToLand false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.ProductOfVesselsBindsTheLand
