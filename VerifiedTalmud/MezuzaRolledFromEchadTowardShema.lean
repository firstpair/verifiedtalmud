import VerifiedTalmud.Catalog
/-! 31b:7–9. The number is the length of the last line in words; view 0 writes the two words at its end, view 1 at its start. The value is the index of the first of the two words. Rav Ḥisda puts them on the last line. The first flag says he rolled it from “eḥad” toward “Shema”, the second that he made its portions closed. Rabbi Ḥelbo reports both. -/
namespace Talmud.MezuzaRolledFromEchadTowardShema
open Catalog

def paragraph7 : List String := ["אמר", "רב", "חסדא", "על", "הארץ", "בשיטה", "אחרונה", "א\"ד", "בסוף", "שיטה", "ואיכא", "דאמרי", "בתחלת", "שיטה"]
def paragraph8 : List String := ["מ\"ד", "בסוף", "שיטה", "(תהלים", "קג,", "יא)", "כגבוה", "שמים", "על", "הארץ", "ומ\"ד", "בתחילת", "שיטה", "כי", "היכי", "דמרחקא", "שמים", "מארץ"]
def paragraph9 : List String := ["א\"ר", "חלבו", "חזינא", "ליה", "לרב", "הונא", "דכריך", "לה", "מאחד", "כלפי", "שמע", "ועושה", "פרשיותיה", "סתומות"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev position (view lineLen : Nat) : Nat := if view == 0 then lineLen - 2 else 0
abbrev rolled (fromEchad closed : Bool) : Bool := fromEchad && closed

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 2 = ["רב", "חסדא"]) else
  if p = «rabbi-helbo» then decide ((words.drop 33).take 1 = ["חלבו"]) else
  if p = «rav-huna» then decide ((words.drop 36).take 2 = ["לרב", "הונא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-helbo» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 3).take 4 = ["על", "הארץ", "בשיטה", "אחרונה"]) ∧
    (2 ≤ n → position 0 n + 2 = n ∧ position 1 n = 0) := by
  refine ⟨by decide, ?_⟩
  intro h
  simp [position]
  omega

theorem consequence (r c : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-helbo» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 38).take 8 = ["דכריך", "לה", "מאחד", "כלפי", "שמע", "ועושה", "פרשיותיה", "סתומות"]) ∧
    (rolled r c = true ↔ r = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases c <;> decide

end Talmud.MezuzaRolledFromEchadTowardShema
