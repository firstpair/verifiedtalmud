import VerifiedTalmud.Catalog
/-! 120a:16–17. The first flag marks a mark that is likely to change after death, the second an exceptional mark. One Sage holds a mole is likely to change after death, so it does not identify the dead man. The flags are as above. Rava says all agree ordinary marks are rabbinic; the dispute is about a mole, an exceptional mark, which identifies even if it might change. -/
namespace Talmud.MoleAfterDeath
open Catalog

def paragraph16 : List String := ["ואיכא", "דאמרי", "הכא", "בשומא", "העשויה", "להשתנות", "לאחר", "מיתה", "קמיפלגי", "מר", "סבר", "עשויה", "להשתנות", "לאחר", "מיתה", "ומר", "סבר", "אינה", "עשויה", "להשתנות", "לאחר", "מיתה"]
def paragraph17 : List String := ["ואיכא", "דאמרי", "אמר", "רבא", "דכולי", "עלמא", "סימנין", "דרבנן", "והכא", "בשומא"]

def words : List String := paragraph16 ++ paragraph17
abbrev identifies (changesAfterDeath exceptional : Bool) : Bool := exceptional || !changesAfterDeath

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 24).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 9).take 6 = ["מר", "סבר", "עשויה", "להשתנות", "לאחר", "מיתה"]) ∧
    (identifies c false = !c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 24).take 8 = ["אמר", "רבא", "דכולי", "עלמא", "סימנין", "דרבנן", "והכא", "בשומא"]) ∧
    (identifies c true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.MoleAfterDeath
