import VerifiedTalmud.Catalog
/-! 25b:2–3. For Rabbi Yohanan because they serve honor, for Rav Nahman because they are costly; metal is both. Bone is costly but not made for honor, so only Rav Nahman treats it like metal. -/
namespace Talmud.BoneVesselsLikeMetal
open Catalog

def paragraph2 : List String := ["מאי", "שנא", "הני", "ומאי", "שנא", "הני", "רבי", "יוחנן", "אמר", "הואיל", "ולכבוד", "עשויין", "רב", "נחמן", "אמר", "הואיל", "ודמיהן", "יקרים"]
def paragraph3 : List String := ["מאי", "בינייהו", "איכא", "בינייהו", "כלי", "עצם", "ואזדא", "רב", "נחמן", "לטעמיה", "דאמר", "רב", "נחמן", "כלי", "עצם", "ככלי", "מתכות", "דמו"]

def words : List String := paragraph2 ++ paragraph3
abbrev needsCompletion (yochananView forHonor expensive : Bool) := if yochananView then forHonor else expensive

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 3 = ["רבי", "יוחנן", "אמר"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 12).take 3 = ["רב", "נחמן", "אמר"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 9).take 9 = ["הואיל", "ולכבוד", "עשויין", "רב", "נחמן", "אמר", "הואיל", "ודמיהן", "יקרים"]) ∧
    (needsCompletion v true true = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 31).take 5 = ["כלי", "עצם", "ככלי", "מתכות", "דמו"]) ∧
    (needsCompletion v false true = !v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.BoneVesselsLikeMetal
