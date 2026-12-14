import VerifiedTalmud.Catalog
/-! 19a:2–3. Three deaths in three consecutive days, one a day, make a plague; fewer is not one. Blight and mildew (two), locusts and caterpillars (two), a wild beast, and the sword: six, since they spread. -/
namespace Talmud.PlagueOfPestilenceInACity
open Catalog

def paragraph2 : List String := ["איזהו", "דבר", "עיר", "המוציאה", "חמש", "מאות", "רגלי", "ויצאו", "ממנה", "ג'", "מתים", "בג'", "ימים", "זה", "אחר", "זה", "הרי", "זה", "דבר", "פחות", "מכאן", "אין", "זה", "דבר"]
def paragraph3 : List String := ["על", "אלו", "מתריעין", "בכל", "מקום", "על", "השדפון", "ועל", "הירקון", "ועל", "הארבה", "ועל", "החסיל", "ועל", "החיה", "רעה", "ועל", "החרב", "מתריעין", "עליה", "מפני", "שהיא", "מכה", "מהלכת"]

def words : List String := paragraph2 ++ paragraph3
abbrev deathsOver (perDay days : Nat) : Nat := perDay * days
abbrev calamities (cropDiseases locusts beasts sword : Nat) : Nat := cropDiseases + locusts + beasts + sword

theorem textualCase (n : Nat) :
    ((words.drop 2).take 5 = ["עיר", "המוציאה", "חמש", "מאות", "רגלי"]) ∧
    (n = 3 → deathsOver 1 n = 3) := by
  refine ⟨by decide, ?_⟩
  unfold deathsOver
  omega

theorem consequence (a b c d : Nat) :
    ((words.drop 29).take 8 = ["על", "השדפון", "ועל", "הירקון", "ועל", "הארבה", "ועל", "החסיל"]) ∧
    (a = 2 → b = 2 → c = 1 → d = 1 → calamities a b c d = 6) := by
  refine ⟨by decide, ?_⟩
  unfold calamities
  omega

end Talmud.PlagueOfPestilenceInACity
