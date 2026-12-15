import VerifiedTalmud.Catalog
/-! 34a:5. Perhaps the second phrase explains the first. The two expressions would then name the same plant. After the anonymous question about “set it”, Rabbi Abbahu contrasts the intended willow with the mountain tzaftzafa. -/
namespace Talmud.ZeiraOnThePlantBesideWater
open Catalog

def words : List String := ["איכא", "דמתני", "לה", "להאי", "קרא", "אמתניתא", "קח", "על", "מים", "רבים", "צפצפה", "שמו", "מתקיף", "לה", "ר'", "זירא", "ודילמא", "פרושי", "קא", "מפרש", "קח", "על", "מים", "רבים", "מאי", "ניהו", "צפצפה", "אם", "כן", "מאי", "שמו", "א\"ר", "אבהו", "אמר", "הקב\"ה", "אני", "אמרתי", "שיהו", "ישראל", "לפני", "כקח", "על", "מים", "רבים", "ומאי", "ניהו", "ערבה", "והן", "שמו", "עצמן", "כצפצפה", "שבהרים"]

abbrev plants (contrast : Bool) := (if contrast then "willow" else "tzaftzafa","tzaftzafa")

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 14).take 2 = ["ר'", "זירא"]) else
  if p = «rabbi-abahu» then decide ((words.drop 32).take 1 = ["אבהו"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 16).take 4 = ["ודילמא", "פרושי", "קא", "מפרש"] ∧
     (words.drop 24).take 3 = ["מאי", "ניהו", "צפצפה"]) ∧
    ((plants false).1 = (plants false).2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 27).take 4 = ["אם", "כן", "מאי", "שמו"] ∧
     (words.drop 44).take 8 = ["ומאי", "ניהו", "ערבה", "והן", "שמו", "עצמן", "כצפצפה", "שבהרים"]) ∧
    (plants true = ("willow","tzaftzafa") ∧ (plants true).1 ≠ (plants true).2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ZeiraOnThePlantBesideWater
