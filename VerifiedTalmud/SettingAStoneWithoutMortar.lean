import VerifiedTalmud.Catalog
/-! 102b:4. The flags mark setting a stone and placing mortar. Shmuel holds that setting a stone in place is building. The baraita holds only the one who places the mortar liable, implying that setting the stone alone is not building. -/
namespace Talmud.SettingAStoneWithoutMortar
open Catalog

def words : List String := ["אמר", "שמואל", "המצדד", "את", "האבן", "חייב", "מיתיבי", "אחד", "נותן", "את", "האבן", "ואחד", "נותן", "את", "הטיט", "הנותן", "את", "הטיט", "חייב"]

abbrev shmuelLiable (stone mortar : Bool) := stone || mortar
abbrev baraitaLiable (stone mortar : Bool) := mortar && (stone || mortar)

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 3 = ["אמר", "שמואל", "המצדד"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 4 = ["המצדד", "את", "האבן", "חייב"]) ∧
    (shmuelLiable true m = true ∧ shmuelLiable false m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (s : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 15).take 4 = ["הנותן", "את", "הטיט", "חייב"]) ∧
    (baraitaLiable s true = true ∧ baraitaLiable s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SettingAStoneWithoutMortar
