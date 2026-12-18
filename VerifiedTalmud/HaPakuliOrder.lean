import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.HaPakuliOrder
open Catalog

/- SOURCE: Megillah 17b:8–10.
MODELING: Encode the fixed order by strictly increasing positions for eighteen blessings, numbered from zero. The separate report about the 120 elders is not assigned exclusively to Yoḥanan. -/

def order (who beforeWhom : Person) (pos : Nat → Nat) :=
  who = «shimon-hapaqoli» ∧ beforeWhom = «rabban-gamliel» ∧
  (∀ i, i < 18 → pos i < 18) ∧ (∀ i, i < 17 → pos i < pos (i+1))

def attribution8 : List String := ["תפלה", "מנא", "לן", "דתניא", "שמעון", "הפקולי", "הסדיר", "שמונה", "עשרה", "ברכות", "לפני", "רבן", "גמליאל", "על", "הסדר", "ביבנה", "אמר", "רבי", "יוחנן", "ואמרי", "לה", "במתניתא", "תנא", "מאה", "ועשרים", "זקנים", "ובהם", "כמה", "נביאים", "תיקנו", "שמונה", "עשרה", "ברכות", "על", "הסדר"]
def attribution10 : List String := ["ומה", "ראו", "לומר", "בינה", "אחר", "קדושה", "שנאמר", "(ישעיהו", "כט,", "כג)", "והקדישו", "את", "קדוש", "יעקב", "ואת", "אלהי", "ישראל", "יעריצו", "וסמיך", "ליה", "וידעו", "תועי", "רוח", "בינה", "ומה", "ראו", "לומר", "תשובה", "אחר", "בינה", "דכתיב", "(ישעיהו", "ו,", "י)", "ולבבו", "יבין", "ושב", "ורפא", "לו"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution8.drop 17).take 2 = ["רבי", "יוחנן"]) else
  if p = «jacob» then decide ((attribution10.drop 13).take 1 = ["יעקב"]) else
  false

theorem lower {p} (h : order «shimon-hapaqoli» «rabban-gamliel» p) (i : Nat)
    (hi : i < 18) : (participant «rabbi-yochanan-b-napacha» = true) ∧
    (i ≤ p i) := by
  refine ⟨by decide, ?_⟩
  induction i with
  | zero => omega
  | succ i ih =>
    have := h.2.2.2 i (by omega)
    specialize ih (by omega)
    omega

theorem exactPosition {p} (h : order «shimon-hapaqoli» «rabban-gamliel» p) (i : Nat)
    (hi : i < 18) : (participant «rabbi-yochanan-b-napacha» = true) ∧
    (p i = i) := by
  refine ⟨by decide, ?_⟩
  have shift : ∀ k, i+k < 18 → p i + k ≤ p (i+k) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have step := h.2.2.2 (i+k) (by omega)
      specialize ih (by omega)
      rw [← Nat.add_assoc, ← Nat.add_assoc]
      omega
  have lo := (lower h i hi).2
  have top := h.2.2.1 (i+(17-i)) (by omega)
  specialize shift (17-i) (by omega)
  omega

theorem opening {p} (h : order «shimon-hapaqoli» «rabban-gamliel» p) :
    (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «jacob» = true) ∧
    (p 3 = p 2 + 1 ∧ p 4 = p 3 + 1) := by
  refine ⟨by decide, ?_⟩
  rw [(exactPosition h 2 (by decide)).2,(exactPosition h 3 (by decide)).2,(exactPosition h 4 (by decide)).2]
  decide

end Talmud.HaPakuliOrder
