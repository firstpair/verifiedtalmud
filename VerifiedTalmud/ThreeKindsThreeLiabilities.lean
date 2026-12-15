import VerifiedTalmud.Catalog
/-! 4a:6–7. The first flag marks a domesticated animal, the second that its kind is named in the verse. The Rabbis read the list as permitting the fat of an undomesticated animal, so without the first flag the fat is permitted. Rabbi Yishmael reads the superfluous sheep and goat as dividing the prohibition, one liability for each kind named; three kinds give three. He is the Tanna Rabbi Yishmael ben Elisha. -/
namespace Talmud.ThreeKindsThreeLiabilities
open Catalog

def paragraph6 : List String := ["ורבנן", "אי", "לא", "כתיב", "שור", "וכשב", "ועז", "ה\"א", "אפילו", "חלב", "חיה", "במשמע", "להכי", "כתב", "שור", "כשב", "ועז", "למימרא", "דחלב", "שור", "וכשב", "ועז", "הוא", "דאסור", "אבל", "דחיה", "שרי"]
def paragraph7 : List String := ["שפיר", "קאמרי", "ליה", "אלא", "היינו", "טעמא", "דרבי", "ישמעאל", "דקסבר", "א\"כ", "לכתוב", "כל", "חלב", "שור", "לא", "תאכלו", "כשב", "ועז", "למה", "לי", "ש\"מ", "לחלק"]

def words : List String := paragraph6 ++ paragraph7
abbrev liabilities (kinds : Nat) (divided : Bool) : Nat := if divided then kinds else 1
abbrev fatForbidden (domestic listed : Bool) : Bool := domestic && listed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 33).take 2 = ["דרבי", "ישמעאל"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 24).take 3 = ["אבל", "דחיה", "שרי"]) ∧
    (fatForbidden false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (k : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 43).take 4 = ["כשב", "ועז", "למה", "לי"]) ∧
    (k = 3 → liabilities k true = 3) := by
  refine ⟨by decide, ?_⟩
  intro h
  subst h
  decide

end Talmud.ThreeKindsThreeLiabilities
