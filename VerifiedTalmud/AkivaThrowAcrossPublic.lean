import VerifiedTalmud.Catalog
/-! 96a:4. Within the listed throw cases, compare ordinary transfer with Rabbi Akiva’s addition. Different endpoint types and a private-to-private crossing are mutually exclusive. -/
namespace Talmud.AkivaThrowAcrossPublic
open Catalog

def words : List String := ["מתני׳", "הזורק", "מרשות", "היחיד", "לרשות", "הרבים", "מרשות", "הרבים", "לרשות", "היחיד", "חייב", "מרשות", "היחיד", "לרשות", "היחיד", "ורשות", "הרבים", "באמצע", "רבי", "עקיבא", "מחייב", "וחכמים", "פוטרין"]

abbrev crossCase (fromPrivate toPrivate publicBetween : Bool) := fromPrivate && toPrivate && publicBetween
abbrev ordinary (a b : Bool) := a != b

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 19).take 1 = ["עקיבא"]) else
  false

theorem textualCase (a b c : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 11).take 12 = ["מרשות", "היחיד", "לרשות", "היחיד", "ורשות", "הרבים", "באמצע", "רבי", "עקיבא", "מחייב", "וחכמים", "פוטרין"]) ∧
    ((ordinary a b || crossCase a b c) ≠ ordinary a b ↔ a = true ∧ b = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

theorem consequence (a b c : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 1).take 10 = ["הזורק", "מרשות", "היחיד", "לרשות", "הרבים", "מרשות", "הרבים", "לרשות", "היחיד", "חייב"]) ∧
    (ordinary a b = true → crossCase a b c = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

end Talmud.AkivaThrowAcrossPublic
