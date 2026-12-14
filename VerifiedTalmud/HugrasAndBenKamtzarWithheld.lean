import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 38a:5–6. Two houses, Garmu and Avtinas, and two individuals, Hugras ben Levi and Ben Kamtzar. The flags mark knowing a skill and refusing to teach it. Hugras ben Levi knew a chapter of song and would not teach it; that combination earns the verse. -/
namespace Talmud.HugrasAndBenKamtzarWithheld
open Catalog

def paragraph5 : List String := ["מתני׳", "ואלו", "לגנאי", "של", "בית", "גרמו", "לא", "רצו", "ללמד", "על", "מעשה", "לחם", "הפנים", "של", "בית", "אבטינס", "לא", "רצו", "ללמד", "על", "מעשה", "הקטורת"]
def paragraph6 : List String := ["הוגרס", "בן", "לוי", "היה", "יודע", "פרק", "בשיר", "ולא", "רצה", "ללמד", "בן", "קמצר", "לא", "רצה", "ללמד", "על", "מעשה", "הכתב", "על", "הראשונים", "נאמר", "(משלי", "י,", "ז)", "זכר", "צדיק", "לברכה", "ועל", "אלו", "נאמר", "(משלי", "י,", "ז)", "ושם", "רשעים", "ירקב"]

def words : List String := paragraph5 ++ paragraph6
abbrev disgraced (houses individuals : Nat) : Nat := houses + individuals
abbrev rots (knewSkill refusedToTeach : Bool) : Bool := knewSkill && refusedToTeach

def inPassage (p : Person) : Bool :=
  if p = «hugras-b-levi» then decide ((words.drop 22).take 4 = ["הוגרס", "בן", "לוי", "היה"]) else
  if p = «ben-qamsar» then decide ((words.drop 32).take 3 = ["בן", "קמצר", "לא"]) else
  false

theorem textualCase (h i : Nat) :
    (inPassage «hugras-b-levi» = true ∧
     inPassage «ben-qamsar» = true ∧
     (words.drop 1).take 5 = ["ואלו", "לגנאי", "של", "בית", "גרמו"] ∧
     (words.drop 13).take 3 = ["של", "בית", "אבטינס"]) ∧
    (h = 2 → i = 2 → disgraced h i = 4) := by
  refine ⟨by decide, ?_⟩
  unfold disgraced
  omega

theorem consequence (k r : Bool) :
    (inPassage «hugras-b-levi» = true ∧
     inPassage «ben-qamsar» = true ∧
     (words.drop 25).take 7 = ["היה", "יודע", "פרק", "בשיר", "ולא", "רצה", "ללמד"] ∧
     (words.drop 55).take 3 = ["ושם", "רשעים", "ירקב"]) ∧
    (rots k r = true ↔ k = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases r <;> decide

end Talmud.HugrasAndBenKamtzarWithheld
