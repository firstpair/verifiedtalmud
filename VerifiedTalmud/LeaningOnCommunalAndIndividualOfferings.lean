import VerifiedTalmud.Catalog
/-! 92a:2–4. The first flag marks a communal offering, the second one of the listed exceptions. Communal offerings have no leaning except the bull for all the mitzvot and the scapegoat; Rabbi Shimon (Rabbi Shimon bar Yoḥai, the Tanna of the Mishna) adds the goats for idol worship. The flags are as before. Every individual offering requires leaning except the firstborn, the animal tithe and the Paschal offering. -/
namespace Talmud.LeaningOnCommunalAndIndividualOfferings
open Catalog

def paragraph2 : List String := ["מתני׳", "כל", "קרבנות", "הצבור", "אין", "בהן", "סמיכה", "חוץ", "מן", "הפר", "הבא", "על", "כל", "המצות", "ושעיר", "המשתלח", "רבי", "שמעון", "אומר", "אף", "שעיר", "עבודת", "כוכבים"]
def paragraph3 : List String := ["כל", "קרבנות", "היחיד", "טעונין", "סמיכה", "חוץ", "מן", "הבכור", "והמעשר", "והפסח"]
def paragraph4 : List String := ["והיורש", "סומך", "ומביא", "נסכים", "ומימר:"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev leaning (communal listedException : Bool) : Bool := if communal then listedException else !listedException

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 16).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 1).take 15 = ["כל", "קרבנות", "הצבור", "אין", "בהן", "סמיכה", "חוץ", "מן", "הפר", "הבא", "על", "כל", "המצות", "ושעיר", "המשתלח"]) ∧
    (leaning true e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 23).take 10 = ["כל", "קרבנות", "היחיד", "טעונין", "סמיכה", "חוץ", "מן", "הבכור", "והמעשר", "והפסח"]) ∧
    (leaning false e = !e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.LeaningOnCommunalAndIndividualOfferings
