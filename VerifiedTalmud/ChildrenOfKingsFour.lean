import VerifiedTalmud.Catalog
/-! 128a:7–8. Abaye names four sages. The first is named only by abbreviation and is not modeled. The passage notes that the first sage’s statement was already given. -/
namespace Talmud.ChildrenOfKingsFour
open Catalog

def paragraph7 : List String := ["אמר", "אביי", "רשב\"ג", "ורבי", "שמעון", "ורבי", "ישמעאל", "ורבי", "עקיבא", "כולהו", "סבירא", "להו", "כל", "ישראל", "בני", "מלכים", "הם"]
def paragraph8 : List String := ["רשב\"ג", "הא", "דאמרן"]

def words : List String := paragraph7 ++ paragraph8


def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 3).take 2 = ["ורבי", "שמעון"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 6).take 1 = ["ישמעאל"]) else
  if p = «rabbi-akiva» then decide ((words.drop 8).take 1 = ["עקיבא"]) else
  false

theorem textualCase (g s i a : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 9).take 8 = ["כולהו", "סבירא", "להו", "כל", "ישראל", "בני", "מלכים", "הם"]) ∧
    (g = 1 → s = 1 → i = 1 → a = 1 → g + s + i + a = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (t d : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 18).take 2 = ["הא", "דאמרן"]) ∧
    (t = 4 → d = 1 → t - d = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ChildrenOfKingsFour
