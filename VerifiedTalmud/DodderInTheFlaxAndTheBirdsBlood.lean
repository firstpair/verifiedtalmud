import VerifiedTalmud.Catalog
/-! 85b:12–13. The first flag marks that he needs the blood, the second the slaughter of a bird over the water. The first flag marks stabbing or tearing instead of slaughter, the second that he needs the blood. -/
namespace Talmud.DodderInTheFlaxAndTheBirdsBlood
open Catalog

def paragraph12 : List String := ["רבי", "חייא", "נפל", "ליה", "יאניבא", "בכיתניה", "אתא", "לקמיה", "דרבי", "אמר", "ליה", "שקול", "עופא", "ושחוט", "על", "בוביתא", "דמיא", "דמורח", "דמא", "ושביק", "ליה"]
def paragraph13 : List String := ["היכי", "עביד", "הכי", "והתניא", "השוחט", "וצריך", "לדם", "חייב", "לכסות", "כיצד", "יעשה", "או", "נוחרו", "או", "עוקרו"]

def words : List String := paragraph12 ++ paragraph13
abbrev slaughterOverWater (needsBlood slaughtered : Bool) := needsBlood && slaughtered
abbrev escapesCovering (stabbedOrTorn needsBlood : Bool) := stabbedOrTorn && needsBlood

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 0).take 3 = ["רבי", "חייא", "נפל"]) else
  if p = «rabi» then decide ((words.drop 7).take 3 = ["לקמיה", "דרבי", "אמר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 11).take 6 = ["שקול", "עופא", "ושחוט", "על", "בוביתא", "דמיא"]) ∧
    (slaughterOverWater true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 32).take 4 = ["או", "נוחרו", "או", "עוקרו"]) ∧
    (escapesCovering s true = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.DodderInTheFlaxAndTheBirdsBlood
