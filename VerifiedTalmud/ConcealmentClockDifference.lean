import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 12a:17-18. Moses could be concealed for three months because the Egyptian count began three months late.
MODEL: Use a common gestation duration g and month indices p for the actual start and r for remarriage. The birth is b and the expected date e.
-/
namespace Talmud.ConcealmentClockDifference
open Catalog

def test (v : Person) (p r g b e : Nat) := v=«moses» ∧ (r=p+3 ∧ b=p+g ∧ e=r+g)

def attribution17 : List String := ["(שמות", "ב,", "ב)", "ותרא", "אותו", "כי", "טוב", "הוא", "תניא", "ר\"מ", "אומר", "טוב", "שמו", "ר'", "יהודה", "אומר", "טוביה", "שמו", "רבי", "נחמיה", "אומר", "הגון", "לנביאות", "אחרים", "אומרים", "נולד", "כשהוא", "מהול", "וחכמים", "אומרים", "בשעה", "שנולד", "משה", "נתמלא", "הבית", "כולו", "אור", "כתיב", "הכא", "ותרא", "אותו", "כי", "טוב", "הוא", "וכתיב", "התם", "(בראשית", "א,", "ד)", "וירא", "אלהים", "את", "האור", "כי", "טוב"]

def participant (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((attribution17.drop 9).take 1 = ["ר\"מ"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution17.drop 13).take 2 = ["ר'", "יהודה"]) else
  if p = «rabbi-nehemiyah» then decide ((attribution17.drop 18).take 2 = ["רבי", "נחמיה"]) else
  false

theorem criterion (p r g b e : Nat) (h : test «moses» p r g b e) :
    (participant «rabbi-meir» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «rabbi-nehemiyah» = true) ∧
    (b+3=e ∧ e-b=r-p) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (p r g b e t : Nat) (h : test «moses» p r g b e) (q : b≤t) :
    (participant «rabbi-meir» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «rabbi-nehemiyah» = true) ∧
    (t<e ↔ t-b=0 ∨ t-b=1 ∨ t-b=2) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

end Talmud.ConcealmentClockDifference
