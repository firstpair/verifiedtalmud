import VerifiedTalmud.Catalog
/-! 16b:20–21. He asks not to sin, not to be ashamed and not to be disgraced before our ancestors, one request each. The first flag marks Torah as one’s craft, the second a faint heart; he asks for the first without the second. Rabbi Ḥiyya is taken as the tanna Rabbi Ḥiyya, as in the series of Sages’ prayers. -/
namespace Talmud.PrayersOfRabbiZeiraAndRabbiHiyya
open Catalog

def paragraph20 : List String := ["ר'", "זירא", "בתר", "דמסיים", "צלותיה", "אמר", "הכי", "יהי", "רצון", "מלפניך", "ה'", "אלהינו", "שלא", "נחטא", "ולא", "נבוש", "ולא", "נכלם", "מאבותינו"]
def paragraph21 : List String := ["ר'", "חייא", "בתר", "דמצלי", "אמר", "הכי", "יהי", "רצון", "מלפניך", "ה'", "אלהינו", "שתהא", "תורתך", "אומנותנו", "ואל", "ידוה", "לבנו", "ואל", "יחשכו", "עינינו."]

def words : List String := paragraph20 ++ paragraph21
abbrev requests (sin shame disgrace : Nat) : Nat := sin + shame + disgrace
abbrev torahAsCraft (torahOccupation heartFaint : Bool) := torahOccupation && !heartFaint

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 1).take 2 = ["זירא", "בתר"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 20).take 2 = ["חייא", "בתר"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 12).take 7 = ["שלא", "נחטא", "ולא", "נבוש", "ולא", "נכלם", "מאבותינו"]) ∧
    (a = 1 → b = 1 → c = 1 → requests a b c = 3) := by
  refine ⟨by decide, ?_⟩
  unfold requests
  omega

theorem consequence (h : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 30).take 6 = ["שתהא", "תורתך", "אומנותנו", "ואל", "ידוה", "לבנו"]) ∧
    (torahAsCraft true false = true ∧ torahAsCraft true true = false ∧ torahAsCraft false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.PrayersOfRabbiZeiraAndRabbiHiyya
