import VerifiedTalmud.Catalog
/-! 85b:11–12. The first flag marks the Nicanor Gate and the second roofs and upper stories. Other parts of the precinct are treated as sanctified. Combine Rabbi Shmuel bar Rav Yitzḥak’s statement with Rav’s. The objection that follows from the saying about the Hallel is not modeled. -/
namespace Talmud.NicanorGateAndRoofs
open Catalog

def paragraph11 : List String := ["ואמר", "רבי", "שמואל", "בר", "רב", "יצחק", "מפני", "מה", "לא", "נתקדשה", "שער", "נקנור", "מפני", "שמצורעין", "עומדין", "שם", "ומכניסין", "בהונות", "ידם:"]
def paragraph12 : List String := ["החלונות", "ועובי", "החומה", "וכו':", "אמר", "רב", "גגין", "ועליות", "לא", "נתקדשו", "איני", "והאמר", "רב", "משום", "רבי", "חייא", "כזיתא", "פסחא", "והלילא", "פקע", "איגרא"]

def words : List String := paragraph11 ++ paragraph12
abbrev sanctified (gate roof : Bool) := !gate && !roof

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-yitzhak» then decide ((words.drop 2).take 4 = ["שמואל", "בר", "רב", "יצחק"]) else
  if p = «rav» then decide ((words.drop 23).take 3 = ["אמר", "רב", "גגין"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 32).take 3 = ["משום", "רבי", "חייא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 8).take 4 = ["לא", "נתקדשה", "שער", "נקנור"]) ∧
    (sanctified true r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (g r : Bool) :
    (inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 25).take 4 = ["גגין", "ועליות", "לא", "נתקדשו"]) ∧
    (sanctified g r = true ↔ g = false ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases r <;> decide

end Talmud.NicanorGateAndRoofs
