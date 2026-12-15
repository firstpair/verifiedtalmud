import VerifiedTalmud.Catalog
/-! 16a:10–12. The flags mark Rabbi Elazar’s split reading and Rav Pappa’s single-tanna reading. Only on Rav Pappa’s reading is it one tanna. The flags mark placing it for the bowl and a wall of a building. Either makes it count; the wall of a cave for the wall’s sake does not. -/
namespace Talmud.BowlOnTheWallCaveOrBuilding
open Catalog

def paragraph10 : List String := ["א\"ר", "אלעזר", "תברא", "מי", "ששנה", "זו", "לא", "שנה", "זו", "רב", "פפא", "אמר", "כולה", "חד", "תנא", "הוא", "הא", "בכותל", "מערה", "הא", "בכותל", "בנין"]
def paragraph11 : List String := ["וה\"ק", "הכופה", "קערה", "על", "הכותל", "בשביל", "שתודח", "ה\"ז", "בכי", "יותן", "הא", "בשביל", "שיודח", "הכותל", "אין", "זה", "בכי", "יותן"]
def paragraph12 : List String := ["בד\"א", "בכותל", "מערה", "אבל", "בכותל", "בנין", "בשביל", "שלא", "ילקה", "הכותל", "הוא", "דאינו", "בכי", "יותן", "הא", "בשביל", "שיודח", "הכותל", "ה\"ז", "בכי", "יותן"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev underIfYuttan (forBowl buildingWall : Bool) : Bool := forBowl || buildingWall
abbrev oneTanna (elazarSplit pappaOne : Bool) : Bool := !elazarSplit && pappaOne

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 1 = ["אלעזר"]) else
  if p = «rav-pappa» then decide ((words.drop 9).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (e p : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 2).take 7 = ["תברא", "מי", "ששנה", "זו", "לא", "שנה", "זו"]) ∧
    (oneTanna e p = true ↔ e = false ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases p <;> decide

theorem consequence (b w : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 54).take 7 = ["הא", "בשביל", "שיודח", "הכותל", "ה\"ז", "בכי", "יותן"]) ∧
    (underIfYuttan b w = false ↔ b = false ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases w <;> decide

end Talmud.BowlOnTheWallCaveOrBuilding
