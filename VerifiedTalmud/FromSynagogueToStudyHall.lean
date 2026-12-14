import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 64a:11. Each flag records one step: leaving the synagogue, entering the study hall and engaging in Torah. The reward is stated for one who completes all three steps. -/
namespace Talmud.FromSynagogueToStudyHall
open Catalog

def words : List String := ["אמר", "רבי", "לוי", "בר", "חייא", "היוצא", "מבית", "הכנסת", "ונכנס", "לבית", "המדרש", "ועוסק", "בתורה", "זוכה", "ומקבל", "פני", "שכינה", "שנאמר", "(תהלים", "פד,", "ח)", "ילכו", "מחיל", "אל", "חיל", "יראה", "אל", "אלהים", "בציון."]

abbrev merits (leftSynagogue enteredHall studied : Bool) := leftSynagogue && enteredHall && studied

def inPassage (p : Person) : Bool :=
  if p = «rabbi-levi-b-hiyya» then decide ((words.drop 2).take 3 = ["לוי", "בר", "חייא"]) else
  false

theorem textualCase (a b c : Bool) :
    (inPassage «rabbi-levi-b-hiyya» = true ∧
     (words.drop 5).take 8 = ["היוצא", "מבית", "הכנסת", "ונכנס", "לבית", "המדרש", "ועוסק", "בתורה"]) ∧
    (merits a b c = true ↔ a = true ∧ b = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-levi-b-hiyya» = true ∧
     (words.drop 13).take 4 = ["זוכה", "ומקבל", "פני", "שכינה"]) ∧
    (merits a b false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.FromSynagogueToStudyHall
