import VerifiedTalmud.Catalog
/-! 100a:3. The first flag marks saying “those Sages”, the second that it is said with contempt. One who speaks of the Sages so is an epikoros; the contempt is the English’s gloss, assumed here. The first flag marks that he said the phrase, the second a sage’s scrupulousness. Though it slipped out by forgetting, he fasted for it. -/
namespace Talmud.LikeThoseSages
open Catalog

def words : List String := ["רב", "פפא", "אמר", "כגון", "דאמר", "הני", "רבנן", "רב", "פפא", "אישתלי", "ואמר", "כגון", "הני", "רבנן", "ואיתיב", "בתעניתא"]

abbrev epikoros (saysThoseSages contemptuous : Bool) := saysThoseSages && contemptuous
abbrev fasts (saidPhrase scrupulous : Bool) := saidPhrase && scrupulous

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 4 = ["רב", "פפא", "אמר", "כגון"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 3).take 4 = ["כגון", "דאמר", "הני", "רבנן"]) ∧
    (epikoros true true = true ∧ epikoros false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 7).take 9 = ["רב", "פפא", "אישתלי", "ואמר", "כגון", "הני", "רבנן", "ואיתיב", "בתעניתא"]) ∧
    (fasts true true = true ∧ fasts false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.LikeThoseSages
