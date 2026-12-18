import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.SuspensionPartition
/-! 30b:8. In the proposed reading of Rabbi Hanina’s statement transmitted by Ravin bar Hinnana, apply Rabbi Shimon Shezuri’s rule from 30b:7 to a nonempty divine name. Only the whole name can be suspended. Formalize the objection conditionally. Only if the proposed identification would require Ravin to be listed with the other reports does his omission exclude it. The next paragraph proposes a different case. -/
namespace Talmud.WhyRavinWouldHaveJoinedTheReports
open Catalog

def words : List String := ["ואם", "איתא", "הוא", "נמי", "לימא"]

abbrev allowed1681 := Talmud.SuspensionPartition.allowed «rabbi-shimon-shezuri»
def inPassage (p : Person) : Bool := [«rabbi-chanina-b-chama»,«ravin-b-hinnana»,«rabbi-shimon-shezuri»].contains p

theorem textualCase (n : Nat) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «ravin-b-hinnana» = true ∧
     inPassage «rabbi-shimon-shezuri» = true ∧
     (words.drop 0).take 5 = ["ואם", "איתא", "הוא", "נמי", "לימא"]) ∧
    (0 < n → allowed1681 n n ∧ ∀ a < n, ¬allowed1681 n a) := by
  refine ⟨by decide, ?_⟩
  unfold allowed1681 Talmud.SuspensionPartition.allowed
  intro h
  refine ⟨⟨rfl,h,rfl⟩, ?_⟩
  intro a ha k
  exact (Nat.ne_of_lt ha) k.2.2

theorem consequence (here listed : Prop) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «ravin-b-hinnana» = true ∧
     inPassage «rabbi-shimon-shezuri» = true ∧
     (words.drop 2).take 3 = ["הוא", "נמי", "לימא"]) ∧
    (((here → listed) ∧ ¬listed) ↔ ¬here ∧ ¬listed) := by
  refine ⟨by decide, ?_⟩
  grind

end Talmud.WhyRavinWouldHaveJoinedTheReports
