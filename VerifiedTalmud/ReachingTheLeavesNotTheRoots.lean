import VerifiedTalmud.Catalog
/-! 119a:4–5. The flags mark reaching the leaves and reaching the roots. Only reaching both is clear; reaching one alone is the dilemma raised by Rav Anan, or Rabbi Yirmeya (the Gemara gives both), and it stands. The flags mark vegetables within the upper owner’s reach and a forced stretch. Efrayim the scribe, citing Reish Lakish, rules with Rabbi Shimon, and King Shapur praised his ruling. Rabbi Shimon of the mishna is taken to be Rabbi Shimon bar Yoḥai; Efrayim the scribe has no catalog entry. -/
namespace Talmud.ReachingTheLeavesNotTheRoots
open Catalog

def paragraph4 : List String := ["בעי", "רב", "ענן", "ואיתימא", "רבי", "ירמיה", "מגיע", "לנופו", "ואין", "מגיע", "לעיקרו", "מגיע", "לעיקרו", "ואין", "מגיע", "לנופו", "מאי", "תיקו:"]
def paragraph5 : List String := ["אמר", "אפרים", "ספרא", "תלמידו", "של", "ריש", "לקיש", "משום", "ריש", "לקיש", "הלכה", "כר\"ש", "אמרוה", "קמיה", "דשבור", "מלכא", "אמר", "להו", "אפריון", "נמטייה", "לרבי", "שמעון:"]

def words : List String := paragraph4 ++ paragraph5
abbrev clearlyUpper (reachLeaves reachRoots : Bool) := reachLeaves && reachRoots
abbrev upperOwns (withinReach forced : Bool) := withinReach && !forced

def inPassage (p : Person) : Bool :=
  if p = «rav-anan» then decide ((words.drop 1).take 2 = ["רב", "ענן"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 4).take 2 = ["רבי", "ירמיה"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 23).take 2 = ["ריש", "לקיש"]) else
  if p = «king-shapur» then decide ((words.drop 32).take 2 = ["דשבור", "מלכא"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 38).take 2 = ["לרבי", "שמעון:"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-anan» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «king-shapur» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 6).take 5 = ["מגיע", "לנופו", "ואין", "מגיע", "לעיקרו"]) ∧
    (clearlyUpper true true = true ∧ clearlyUpper true false = false ∧ clearlyUpper false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (w f : Bool) :
    (inPassage «rav-anan» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «king-shapur» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 25).take 4 = ["משום", "ריש", "לקיש", "הלכה"]) ∧
    (upperOwns true false = true ∧ upperOwns w true = false ∧ upperOwns false f = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases f <;> decide

end Talmud.ReachingTheLeavesNotTheRoots
