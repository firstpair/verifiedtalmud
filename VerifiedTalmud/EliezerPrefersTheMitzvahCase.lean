import VerifiedTalmud.Catalog
/-! 69a:1. Model the preference invoked in Rabbi Eliezer’s reply as one possible exception to a rabbinic restriction. Give a counterexample to the attempted inference without generalizing the permission to all observances. -/
namespace Talmud.EliezerPrefersTheMitzvahCase
open Catalog

def words : List String := ["ור'", "אליעזר", "שבות", "דמצוה", "עדיף", "ליה"]

abbrev relaxation (priority mitzvah : Bool) := priority && mitzvah

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 0).take 2 = ["ור'", "אליעזר"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 2).take 4 = ["שבות", "דמצוה", "עדיף", "ליה"]) ∧
    (relaxation p false = false ∧ relaxation p true = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 6 = ["ור'", "אליעזר", "שבות", "דמצוה", "עדיף", "ליה"]) ∧
    (¬ (∀ p : Bool, relaxation p false = false → relaxation p true = false)) := by
  refine ⟨by decide, ?_⟩
  intro h
  have bad := h true rfl
  contradiction

end Talmud.EliezerPrefersTheMitzvahCase
