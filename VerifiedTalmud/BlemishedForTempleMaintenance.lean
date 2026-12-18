import VerifiedTalmud.Catalog
/-! 7b:1. The baraita follows Rava at 7a:16–17. The first flag says whether the animal is consecrated for the altar, the second whether it is a vow rather than a gift. Only Temple maintenance is permitted, which is why Rava counts any consecration for the altar, even for libation money, as disgraceful. -/
namespace Talmud.BlemishedForTempleMaintenance
open Catalog

def words : List String := ["נדבה", "תעשה", "[אותו]", "זה", "קדשי", "בדק", "הבית", "ואין", "לי", "אלא", "נדבה", "נדר", "מנין", "ת\"ל", "ולנדר"]

def context7ap16 : List String := ["אמר", "רבא", "השתא", "דאמור", "טעמא", "דבעל", "מום", "דלקי", "משום", "דבזיא", "מילתייהו", "אפילו", "למקדיש", "ליה", "לדמי", "נסכים", "נמי", "לקי"]
abbrev permitted2172 (altar _vow : Bool) := !altar
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context7ap16.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 3).take 12 = ["זה", "קדשי", "בדק", "הבית", "ואין", "לי", "אלא", "נדבה", "נדר", "מנין", "ת\"ל", "ולנדר"]) ∧
    (permitted2172 false v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (a v : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 7 = ["נדבה", "תעשה", "[אותו]", "זה", "קדשי", "בדק", "הבית"]) ∧
    (permitted2172 a v = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases v <;> decide

end Talmud.BlemishedForTempleMaintenance
