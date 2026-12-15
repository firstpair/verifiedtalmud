import VerifiedTalmud.Catalog
/-! 47a:5–6. The first flag marks descent from the robber, the second a claim based on the grandfather’s possession. When he claims by his grandfather’s claim he has no presumption. The first flag marks one known to have seized this field (Rabbi Yoḥanan), the second a family that kills over money (Rav Ḥisda). The model counts either. -/
namespace Talmud.GrandsonOfTheRobber
open Catalog

def paragraph5 : List String := ["אמר", "רבא", "פעמים", "שאפילו", "בן", "בנו", "של", "גזלן", "נמי", "אין", "לו", "חזקה", "היכי", "דמי", "כגון", "דקא", "אתי", "בטענתא", "דאבא", "דאבוה"]
def paragraph6 : List String := ["היכי", "דמי", "גזלן", "אמר", "רבי", "יוחנן", "כגון", "שהוחזק", "על", "שדה", "זו", "בגזלנותא", "ורב", "חסדא", "אמר", "כגון", "דבית", "פלוני", "שהורגין", "נפשות", "על", "עסקי", "ממון:"]

def words : List String := paragraph5 ++ paragraph6
abbrev hasPresumption (robbersLine viaGrandfathersClaim : Bool) : Bool := !(robbersLine && viaGrandfathersClaim)
abbrev robber (seizedThisField killsForMoney : Bool) : Bool := seizedThisField || killsForMoney

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אמר", "רבא", "פעמים"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 23).take 4 = ["אמר", "רבי", "יוחנן", "כגון"]) else
  if p = «rav-chisda» then decide ((words.drop 32).take 3 = ["ורב", "חסדא", "אמר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 14).take 6 = ["כגון", "דקא", "אתי", "בטענתא", "דאבא", "דאבוה"]) ∧
    (hasPresumption true true = false ∧ hasPresumption false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (k : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 27).take 5 = ["שהוחזק", "על", "שדה", "זו", "בגזלנותא"]) ∧
    (robber true k = true ∧ robber false true = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.GrandsonOfTheRobber
