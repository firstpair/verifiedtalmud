import VerifiedTalmud.Catalog
/-! 59b:17. The first flag marks that he already owns similar vessels, the second that the ruling follows Rabbi Yoḥanan; on Rav Huna’s view he blesses only when he owns none like them. On Rabbi Yoḥanan’s view (second flag true) the blessing is said whether or not he owns similar vessels. -/
namespace Talmud.NewVesselBlessingDispute
open Catalog

def words : List String := ["בנה", "בית", "חדש", "וקנה", "כלים", "חדשים", "וכו':", "א\"ר", "הונא", "לא", "שנו", "אלא", "שאין", "לו", "כיוצא", "בהן", "אבל", "יש", "לו", "כיוצא", "בהן", "א\"צ", "לברך", "ור'", "יוחנן", "אמר", "אפילו", "יש", "לו", "כיוצא", "בהן", "צריך", "לברך"]

abbrev mustBless (hasSimilar followsYohanan : Bool) := followsYohanan || !hasSimilar

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 7).take 2 = ["א\"ר", "הונא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 23).take 3 = ["ור'", "יוחנן", "אמר"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 7 = ["לא", "שנו", "אלא", "שאין", "לו", "כיוצא", "בהן"]) ∧
    (mustBless h false = !h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 26).take 7 = ["אפילו", "יש", "לו", "כיוצא", "בהן", "צריך", "לברך"]) ∧
    (mustBless h true = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.NewVesselBlessingDispute
