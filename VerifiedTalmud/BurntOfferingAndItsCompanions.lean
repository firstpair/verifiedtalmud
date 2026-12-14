import VerifiedTalmud.Catalog
/-! 73b:13. The flags mark following Rabbi Akiva and reading the burnt-offering together with its companions. Rabbi Yosei HaGelili includes them anyway. Rabbi Akiva reads “burnt-offering” as including its companions, so it holds for him too. -/
namespace Talmud.BurntOfferingAndItsCompanions
open Catalog

def words : List String := ["לימא", "ר'", "יוסי", "הגלילי", "ולא", "רבי", "עקיבא", "אפילו", "תימא", "רבי", "עקיבא", "עולה", "וכל", "חבירתה"]

abbrev gentileVowsIncluded (followsAkiva includesCompanions : Bool) : Bool := !followsAkiva || includesCompanions

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 2).take 3 = ["יוסי", "הגלילי", "ולא"]) else
  if p = «rabbi-akiva» then decide ((words.drop 4).take 3 = ["ולא", "רבי", "עקיבא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 2).take 5 = ["יוסי", "הגלילי", "ולא", "רבי", "עקיבא"]) ∧
    (gentileVowsIncluded false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a c : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 7).take 7 = ["אפילו", "תימא", "רבי", "עקיבא", "עולה", "וכל", "חבירתה"]) ∧
    (gentileVowsIncluded a true = true ∧ gentileVowsIncluded true c = c) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases c <;> decide

end Talmud.BurntOfferingAndItsCompanions
