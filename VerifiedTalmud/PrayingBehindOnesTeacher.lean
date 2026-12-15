import VerifiedTalmud.Catalog
/-! 27b:1–2. Flags: directly beside his teacher, directly behind him; he may stand in neither place. Rabbi Eliezer (ben Hyrcanus, in a baraita) lists praying behind his teacher, greeting him, returning his greeting, disputing his academy, and saying what he did not hear from him. -/
namespace Talmud.PrayingBehindOnesTeacher
open Catalog

def paragraph1 : List String := ["לא", "כנגד", "רבו", "ולא", "אחורי", "רבו"]
def paragraph2 : List String := ["ותניא", "רבי", "אליעזר", "אומר", "המתפלל", "אחורי", "רבו", "והנותן", "שלום", "לרבו", "והמחזיר", "שלום", "לרבו", "והחולק", "על", "ישיבתו", "של", "רבו", "והאומר", "דבר", "שלא", "שמע", "מפי", "רבו", "גורם", "לשכינה", "שתסתלק", "מישראל"]

def words : List String := paragraph1 ++ paragraph2
abbrev mayStand (besideTeacher behindTeacher : Bool) : Bool := !besideTeacher && !behindTeacher
abbrev offenses (p : Person) : Nat := if p = «rabbi-eliezer-b-hyrcanus» then 5 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 7).take 2 = ["רבי", "אליעזר"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 6 = ["לא", "כנגד", "רבו", "ולא", "אחורי", "רבו"]) ∧
    (mayStand a b = true ↔ (a = false ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 10).take 20 = ["המתפלל", "אחורי", "רבו", "והנותן", "שלום", "לרבו", "והמחזיר", "שלום", "לרבו", "והחולק", "על", "ישיבתו", "של", "רבו", "והאומר", "דבר", "שלא", "שמע", "מפי", "רבו"]) ∧
    (offenses «rabbi-eliezer-b-hyrcanus» = 5) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PrayingBehindOnesTeacher
