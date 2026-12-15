import VerifiedTalmud.Catalog
/-! 3:2:3. Follow the aligned reading of Hizqiah. Use the catalog’s unqualified Hizqiah alias for the sage. Take the owners’ other requirements as met. Counting changes only the last requirement in this formalization. -/
namespace Talmud.TheOutstandingCreditByCounting
open Catalog

def words : List String := ["חִזְקִיָּה", "אָמַר", "אֵינוֹ", "הֶבְקֵר", "מְחוּסָּר", "לְבַעֲלִין", "אֶלָּא", "בִזְכִיָיה", "מִנְיָין."]

abbrev complete (otherRequirements counted : Bool) := otherRequirements && counted

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 0).take 1 = ["חִזְקִיָּה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 0).take 6 = ["חִזְקִיָּה", "אָמַר", "אֵינוֹ", "הֶבְקֵר", "מְחוּסָּר", "לְבַעֲלִין"]) ∧
    (complete true c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (o : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 6).take 3 = ["אֶלָּא", "בִזְכִיָיה", "מִנְיָין."]) ∧
    (complete o false ≠ complete o true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.TheOutstandingCreditByCounting
