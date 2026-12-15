import VerifiedTalmud.Catalog
/-! 61b:5–8. Track dependence of the Gilead share first and the share elsewhere second in the suggested readings. After Meir’s intervention the parable assumes the original share would already be available. -/
namespace Talmud.BeforeAndAfterMeirsPossessionArgument
open Catalog

def paragraph5 : List String := ["והא", "לא", "דמיא", "משל", "למתניתין", "התם", "קתני", "יש", "במשמע", "שאפילו", "בארץ", "כנען", "לא", "ינחלו", "אלמא", "כפילה", "לארץ", "גלעד", "נמי", "מהני"]
def paragraph6 : List String := ["והכא", "קתני", "מי", "גרם", "לו", "לירש", "עם", "אחיו", "בשאר", "נכסים", "כפילו", "גרם", "לו", "אלמא", "כפילה", "לשאר", "נכסים", "הוא", "דקמהני"]
def paragraph7 : List String := ["לא", "קשיא", "הא", "מקמי", "דנימא", "ליה", "רבי", "מאיר", "ונאחזו"]
def paragraph8 : List String := ["הא", "לבתר", "דנימא", "ליה", "ר'", "מאיר", "ונאחזו"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev dependsOnDoubling (afterMeir : Bool) := (!afterMeir,true)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 45).take 2 = ["רבי", "מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 14).take 6 = ["אלמא", "כפילה", "לארץ", "גלעד", "נמי", "מהני"] ∧
     (words.drop 33).take 6 = ["אלמא", "כפילה", "לשאר", "נכסים", "הוא", "דקמהני"] ∧
     (words.drop 41).take 7 = ["הא", "מקמי", "דנימא", "ליה", "רבי", "מאיר", "ונאחזו"]) ∧
    (dependsOnDoubling false = (true,true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 41).take 7 = ["הא", "מקמי", "דנימא", "ליה", "רבי", "מאיר", "ונאחזו"] ∧
     (words.drop 48).take 7 = ["הא", "לבתר", "דנימא", "ליה", "ר'", "מאיר", "ונאחזו"]) ∧
    (dependsOnDoubling a = (false,true) ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.BeforeAndAfterMeirsPossessionArgument
