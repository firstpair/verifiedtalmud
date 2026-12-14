import VerifiedTalmud.Catalog
/-! 66b:6–7. A true flag marks Rava’s position; for Abaye the text asks whether it must be so. The flags record a hot loaf and an open barrel. -/
namespace Talmud.HotLoafOnOpenBarrel
open Catalog

def paragraph6 : List String := ["לרבא", "ודאי", "תנאי", "היא", "לאביי", "מי", "לימא", "תנאי", "היא"]
def paragraph7 : List String := ["אמר", "לך", "אביי", "לאו", "מי", "איתמר", "עלה", "אמר", "רבה", "בר", "בר", "חנה", "אמר", "ר\"ל", "בפת", "חמה", "וחבית", "פתוחה"]

def words : List String := paragraph6 ++ paragraph7
abbrev tannaiticForRava (isRava : Bool) := isRava
abbrev agreedCase (hotBread openBarrel : Bool) := hotBread && openBarrel

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["לרבא"]) else
  if p = «abaye» then decide ((words.drop 11).take 1 = ["אביי"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 17).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 0).take 4 = ["לרבא", "ודאי", "תנאי", "היא"]) ∧
    (tannaiticForRava r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (h o : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 23).take 4 = ["בפת", "חמה", "וחבית", "פתוחה"]) ∧
    (agreedCase h o = true ↔ h = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases o <;> decide

end Talmud.HotLoafOnOpenBarrel
