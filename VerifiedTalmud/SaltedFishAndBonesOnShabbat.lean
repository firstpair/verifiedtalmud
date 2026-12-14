import VerifiedTalmud.Catalog
/-! 128a:20–21. Salted fish is fit for people; unsalted fish is modeled as fit for neither. Meat, salted or not, is fit at least for dogs. The anonymous ruling follows Rabbi Shimon. They are food for dogs, which suffices even though people do not eat them. -/
namespace Talmud.SaltedFishAndBonesOnShabbat
open Catalog

def paragraph20 : List String := ["ת\"ר", "דג", "מליח", "מותר", "לטלטלו", "דג", "תפל", "אסור", "לטלטלו", "בשר", "בין", "תפל", "ובין", "מליח", "מותר", "לטלטלו", "(וסתמא", "כרבי", "שמעון)"]
def paragraph21 : List String := ["תנו", "רבנן", "מטלטלין", "את", "העצמות", "מפני", "שהוא", "מאכל", "לכלבים"]

def words : List String := paragraph20 ++ paragraph21
abbrev mayMove (fitForPeople fitForDogs : Bool) := fitForPeople || fitForDogs

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 17).take 2 = ["כרבי", "שמעון)"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 1).take 8 = ["דג", "מליח", "מותר", "לטלטלו", "דג", "תפל", "אסור", "לטלטלו"]) ∧
    (mayMove false false = false ∧ mayMove true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (p : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 21).take 7 = ["מטלטלין", "את", "העצמות", "מפני", "שהוא", "מאכל", "לכלבים"]) ∧
    (mayMove p true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.SaltedFishAndBonesOnShabbat
