import VerifiedTalmud.Catalog
/-! 63a:3–5. Count one for the sword, the bow, the shield, the club and the spear. The first flag marks a weapon; the second selects Rabbi Eliezer’s view, that weapons are a man’s ornaments. The Rabbis call them a disgrace, so the first ruling of the mishna stands for them. -/
namespace Talmud.WeaponsOrnamentOrDisgrace
open Catalog

def paragraph3 : List String := ["מתני׳", "לא", "יצא", "האיש", "לא", "בסייף", "ולא", "בקשת", "ולא", "בתריס", "ולא", "באלה", "ולא", "ברומח", "ואם", "יצא", "חייב", "חטאת"]
def paragraph4 : List String := ["רבי", "אליעזר", "אומר", "תכשיטין", "הן", "לו"]
def paragraph5 : List String := ["וחכ\"א", "אינן", "אלא", "לגנאי", "שנאמר", "(ישעיהו", "ב,", "ד)", "וכתתו", "חרבותם", "לאתים", "וחניתותיהם", "למזמרות", "ולא", "ישא", "גוי", "אל", "גוי", "חרב", "ולא", "ילמדו", "עוד", "מלחמה"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev liableForWeapon (weapon eliezer : Bool) : Bool := weapon && !eliezer

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 19).take 1 = ["אליעזר"]) else
  false

theorem textualCase (a b c d e : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 5).take 1 = ["בסייף"] ∧
     (words.drop 7).take 1 = ["בקשת"] ∧
     (words.drop 9).take 1 = ["בתריס"] ∧
     (words.drop 11).take 1 = ["באלה"] ∧
     (words.drop 13).take 1 = ["ברומח"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → e = 1 → a + b + c + d + e = 5) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 21).take 3 = ["תכשיטין", "הן", "לו"] ∧
     (words.drop 25).take 3 = ["אינן", "אלא", "לגנאי"]) ∧
    (liableForWeapon true false = true ∧ liableForWeapon true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WeaponsOrnamentOrDisgrace
