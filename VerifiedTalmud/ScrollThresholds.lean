import VerifiedTalmud.Catalog
/-! Menachot 29b:14–17, 30a:1. DISPUTE: uniform columns with
missing letters. MODEL: extend the stated thresholds monotonically;
distinguish an exception from the basic cutoff. The majority
condition is an independent input, not computed from the errors. -/
namespace Talmud.ScrollThresholds
open Catalog

def reportedLimit (speaker : Person) (later : Bool) (missing : Nat) :=
  speaker=«rav» ∧ missing ≤ (if later then 3 else 2)

def rescue (via teacher responder : Person) (good total : Nat) (cols : List Nat) :=
  via=«rav-yitzhak-b-shmuel-b-marta» ∧ teacher=«rav» ∧ responder=«rav-yosef-b-chiyya» ∧ 2*good>total ∧
    ∃ n ∈ cols, n≤3

theorem dispute (n : Nat) :
    (reportedLimit «rav» true n ∧ ¬ reportedLimit «rav» false n) ↔ n=3 := by
  simp [reportedLimit]
  omega

theorem witness (a b : List Nat) (g t : Nat) :
    rescue «rav-yitzhak-b-shmuel-b-marta» «rav» «rav-yosef-b-chiyya» g t (a++b) ↔
      rescue «rav-yitzhak-b-shmuel-b-marta» «rav» «rav-yosef-b-chiyya» g t a ∨ rescue «rav-yitzhak-b-shmuel-b-marta» «rav» «rav-yosef-b-chiyya» g t b := by
  simp [rescue]
  grind

theorem edge (g t : Nat) (h : 2*g>t) (a : List Nat) (bad : ∀ n ∈ a, 4≤n) (e : Nat) :
    rescue «rav-yitzhak-b-shmuel-b-marta» «rav» «rav-yosef-b-chiyya» g t (e::a) ↔ e≤3 := by
  simp [rescue,h]
  grind

theorem tie (g : Nat) (a : List Nat) : ¬ rescue «rav-yitzhak-b-shmuel-b-marta» «rav» «rav-yosef-b-chiyya» g (g+g) (0::a) := by
  simp [rescue]
  omega

theorem countInsufficient (g t : Nat) (h : 2*g>t) :
    rescue «rav-yitzhak-b-shmuel-b-marta» «rav» «rav-yosef-b-chiyya» g t [3,5] ∧ ¬ rescue «rav-yitzhak-b-shmuel-b-marta» «rav» «rav-yosef-b-chiyya» g t [4,4] ∧
      ([3,5] : List Nat).sum = [4,4].sum := by
  simp [rescue,h]

def burden (speaker : Person) (errors : List (Nat × Nat)) :=
  if speaker=«rabbi-abba» then (errors.map Prod.fst).sum else 0

theorem extra (xs : List (Nat × Nat)) (n : Nat) :
    burden «rabbi-abba» ((0,n)::xs) = burden «rabbi-abba» xs := by
  simp [burden]

theorem sameTotal (n : Nat) (h : n>0) :
    burden «rabbi-abba» [(0,n)] < burden «rabbi-abba» [(n,0)] := by
  simp [burden,h]

end Talmud.ScrollThresholds
