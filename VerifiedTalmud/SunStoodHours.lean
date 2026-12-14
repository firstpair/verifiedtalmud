import VerifiedTalmud.Catalog
/-! 25a:6. Take the two periods of standing in Rabbi Shmuel bar Naḥmani’s reckoning, each twenty-four hours. Add two movements of six hours to the standing time. This is arithmetic on the stated figures only. -/
namespace Talmud.SunStoodHours
open Catalog

def words : List String := ["ר'", "שמואל", "בר", "נחמני", "אמר", "ארבעים", "ושמונה", "אזיל", "שית", "וקם", "עשרים", "וארבעה", "אזיל", "שית", "וקם", "כ\"ד", "מקיש", "עמידתו", "לביאתו", "מה", "ביאתו", "כיום", "תמים", "אף", "עמידתו", "כיום", "תמים"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 1).take 3 = ["שמואל", "בר", "נחמני"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 5).take 7 = ["ארבעים", "ושמונה", "אזיל", "שית", "וקם", "עשרים", "וארבעה"]) ∧
    (a = 24 → b = 24 → a + b = 48) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (m s : Nat) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 19).take 8 = ["מה", "ביאתו", "כיום", "תמים", "אף", "עמידתו", "כיום", "תמים"]) ∧
    (m = 6 → s = 48 → 2*m + s = 60) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SunStoodHours
