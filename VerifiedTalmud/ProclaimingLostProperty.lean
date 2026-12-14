import VerifiedTalmud.Catalog
/-! 28b:2–3. Three days to travel home, three to return and one day to proclaim. The first flag marks a rule like that ascribed to the Persians, the second that an item was found. Rabbi Ami is told that no such rule applies to him. -/
namespace Talmud.ProclaimingLostProperty
open Catalog

def paragraph2 : List String := ["ת\"ר", "בראשונה", "כל", "מי", "שמצא", "אבידה", "היה", "מכריז", "עליה", "שלשה", "רגלים", "ואחר", "רגל", "אחרון", "שבעת", "ימים", "כדי", "שילך", "שלשה", "ויחזור", "שלשה", "ויכריז", "יום", "אחד", "משחרב", "בית", "המקדש", "שיבנה", "במהרה", "בימינו", "התקינו", "שיהו", "מכריזים", "בבתי", "כנסיות", "ובבתי", "מדרשות", "ומשרבו", "האנסים", "התקינו", "שיהו", "מודיעין", "לשכיניו", "ולמיודעיו", "ודיו"]
def paragraph3 : List String := ["מאי", "משרבו", "האנסין", "דאמרי", "אבידתא", "למלכא", "רבי", "אמי", "אשכח", "אודייא", "דדינרי", "חזייה", "ההוא", "בר", "נש", "דקא", "מירתת", "א\"ל", "זיל", "שקול", "לנפשך", "דלאו", "פרסאי", "אנן", "דאמרי", "אבידתא", "למלכא"]

def words : List String := paragraph2 ++ paragraph3
abbrev goesToKing (persianRule found : Bool) := persianRule && found

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 51).take 3 = ["רבי", "אמי", "אשכח"]) else
  false

theorem textualCase (g r p : Nat) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 16).take 8 = ["כדי", "שילך", "שלשה", "ויחזור", "שלשה", "ויכריז", "יום", "אחד"]) ∧
    (g = 3 → r = 3 → p = 1 → g + r + p = 7) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (f : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 66).take 6 = ["דלאו", "פרסאי", "אנן", "דאמרי", "אבידתא", "למלכא"]) ∧
    (goesToKing false f = false ∧ (goesToKing true f = true ↔ f = true)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ProclaimingLostProperty
