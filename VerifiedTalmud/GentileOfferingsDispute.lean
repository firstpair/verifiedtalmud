import VerifiedTalmud.Catalog
/-! 45a:2. Count the three named prohibitions together with slaughter outside. A true flag marks an offering consecrated by a gentile. Treat the four liabilities together. -/
namespace Talmud.GentileOfferingsDispute
open Catalog

def words : List String := ["מתני׳", "קדשי", "עובדי", "כוכבים", "אין", "חייבין", "עליהן", "משום", "פיגול", "נותר", "וטמא", "והשוחטן", "בחוץ", "פטור", "דברי", "רבי", "שמעון", "רבי", "יוסי", "מחייב:"]

abbrev shimonLiable (gentile : Bool) := !gentile
abbrev yoseLiable (_gentile : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 16).take 1 = ["שמעון"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 18).take 1 = ["יוסי"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 4).take 7 = ["אין", "חייבין", "עליהן", "משום", "פיגול", "נותר", "וטמא"] ∧
     (words.drop 11).take 3 = ["והשוחטן", "בחוץ", "פטור"]) ∧
    (k = 3 → k + 1 = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (g : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 17).take 3 = ["רבי", "יוסי", "מחייב:"]) ∧
    (shimonLiable g ≠ yoseLiable g ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.GentileOfferingsDispute
