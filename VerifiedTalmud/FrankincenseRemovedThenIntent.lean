import VerifiedTalmud.Catalog
/-! 59b:16–18. The first flag marks an offering already rejected by the oil placed on it, the second the Torah’s calling it a sin offering. Intent disqualifies whatever has not been rejected. Abaye: the Torah calls it a sin offering, so it is treated like one. Rava: the mishna follows Ḥanan the Egyptian, who does not recognize rejection. A rejected offering not called a sin offering would not be disqualified. -/
namespace Talmud.FrankincenseRemovedThenIntent
open Catalog

def paragraph16 : List String := ["ותיהוי", "פך", "ואמאי", "פסלה", "במחשבה", "דחוי", "הוא"]
def paragraph17 : List String := ["אמר", "אביי", "חטאת", "קרייה", "רחמנא", "רבא", "אמר", "הא", "מני", "חנן", "המצרי", "הוא", "דלית", "ליה", "דחויין"]
def paragraph18 : List String := ["דתניא", "חנן", "המצרי", "אומר", "אפילו", "דם", "בכוס", "מביא", "חבירו", "שלא", "בהגרלה", "ומזווג", "לו"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev intentDisqualifies (rejected calledSinOffering : Bool) := !rejected || calledSinOffering

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 7).take 2 = ["אמר", "אביי"]) else
  if p = «rava» then decide ((words.drop 12).take 2 = ["רבא", "אמר"]) else
  if p = «chanan-the-egyptian» then decide ((words.drop 16).take 2 = ["חנן", "המצרי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «chanan-the-egyptian» = true ∧
     (words.drop 2).take 5 = ["ואמאי", "פסלה", "במחשבה", "דחוי", "הוא"]) ∧
    (intentDisqualifies false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (r : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «chanan-the-egyptian» = true ∧
     (words.drop 9).take 3 = ["חטאת", "קרייה", "רחמנא"]) ∧
    (intentDisqualifies r true = true ∧ intentDisqualifies true false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.FrankincenseRemovedThenIntent
