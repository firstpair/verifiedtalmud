import VerifiedTalmud.Catalog
/-! Megillah 13a:10–12. SOURCE: three statements about the primary
name. Only explicit statements of the form X שמה enter this parser.
The explanations and their historical truth are outside the parser.
MODEL: both names point to one catalog person, the speaker is a separate key. -/
namespace Talmud.EstherReports
open Catalog

def first : List String := ["ר\"מ", "אומר", "אסתר", "שמה"]
def second : List String := ["רבי", "יהודה", "אומר", "הדסה", "שמה"]
def third : List String := ["ר'", "נחמיה", "אומר", "הדסה", "שמה"]

inductive Name | esther | hadassah deriving DecidableEq
def readClaim : List String → Option (Person × Person × Name)
  | ["ר\"מ","אומר","אסתר","שמה"] => some («rabbi-meir»,«esther»,.esther)
  | ["רבי","יהודה","אומר","הדסה","שמה"] => some («rabbi-yehudah-b-ilai»,«esther»,.hadassah)
  | ["ר'","נחמיה","אומר","הדסה","שמה"] => some («rabbi-nehemiyah»,«esther»,.hadassah)
  | _ => none

def agrees (f : Person → Person → Name) (ws : List String) :=
  ∀ a p n, readClaim ws = some (a,p,n) → f a p = n

theorem parseClaims :
    readClaim first = some («rabbi-meir»,«esther»,.esther) ∧
    readClaim second = some («rabbi-yehudah-b-ilai»,«esther»,.hadassah) ∧
    readClaim third = some («rabbi-nehemiyah»,«esther»,.hadassah) := by decide

theorem constraints (f : Person → Person → Name) :
    agrees f first ∧ agrees f second ∧ agrees f third ↔
    f «rabbi-meir» «esther» = .esther ∧ f «rabbi-yehudah-b-ilai» «esther» = .hadassah ∧ f «rabbi-nehemiyah» «esther» = .hadassah := by
  simp [agrees,parseClaims]

theorem witness : ∃ f, agrees f first ∧ agrees f second ∧ agrees f third ∧
    f «rabbi-meir» «esther» ≠ f «rabbi-nehemiyah» «esther» := by
  refine ⟨fun a _ => if a=«rabbi-meir» then .esther else .hadassah, ?_⟩
  simp [agrees,parseClaims]
  <;> decide

theorem mustDistinguish {α : Type} (k : Person → α) (g : α → Person → Name)
    (m : agrees (fun a => g (k a)) first)
    (y : agrees (fun a => g (k a)) second)
    (n : agrees (fun a => g (k a)) third) :
    k «rabbi-meir» ≠ k «rabbi-yehudah-b-ilai» ∧ k «rabbi-meir» ≠ k «rabbi-nehemiyah» := by
  obtain ⟨h,i,j⟩ := (constraints _).mp ⟨m,y,n⟩
  constructor <;> intro e <;> rw [e] at h <;> simp_all

theorem twoSuffice :
    ∃ (k : Person → Bool) (g : Bool → Person → Name), k «rabbi-yehudah-b-ilai»=k «rabbi-nehemiyah» ∧
      agrees (fun a => g (k a)) first ∧ agrees (fun a => g (k a)) second ∧
      agrees (fun a => g (k a)) third := by
  refine ⟨fun a => decide (a=«rabbi-meir»), fun b _ => if b then .esther else .hadassah, by decide, ?_⟩
  rw [constraints]
  decide

end Talmud.EstherReports
