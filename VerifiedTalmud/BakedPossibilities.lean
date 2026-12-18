import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 105a:18-20. Rabbi Yirmeya tests the five offerings against Rabbi Shimon’s permission to mix. The English explains the count of fourteen.
MODEL: Index the three nonbaked choices first. Index baked compositions by loaf count starting at index three, including both pure endpoints.
-/
namespace Talmud.BakedPossibilities
open Catalog

def test (v : Person) (n index loaves wafers : Nat) := v=«rabbi-yirmeyah» ∧ loaves+wafers=n ∧ index=3+loaves

def attribution19 : List String := ["אמר", "רבי", "ירמיה", "דלא", "כרבי", "שמעון", "דאי", "רבי", "שמעון", "כיון", "דאמר", "מחצה", "חלות", "ומחצה", "רקיקין", "יביא"]
def attribution20 : List String := ["אי", "נמי", "סבר", "לה", "כר'", "יהודה", "דאמר", "כל", "המנחות", "באות", "עשר", "איכא", "לספוקה", "בארבע", "עשרה", "מנחות"]

def participant (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((attribution19.drop 4).take 2 = ["כרבי", "שמעון"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution20.drop 4).take 2 = ["כר'", "יהודה"]) else
  false

theorem range (n i : Nat) :
    (participant «shimon-bar-yochai» = true ∧
     participant «rabbi-yehudah-b-ilai» = true) ∧
    ((∃ l w, test «rabbi-yirmeyah» n i l w) ↔ 3≤i ∧ i<n+4) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨l,w,h⟩; unfold test at h; omega
  · intro h; exact ⟨i-3,n-(i-3),by simp [test]; omega⟩

theorem injective (n i a b c d : Nat) (h : test «rabbi-yirmeyah» n i a b) (k : test «rabbi-yirmeyah» n i c d) :
    (participant «shimon-bar-yochai» = true ∧
     participant «rabbi-yehudah-b-ilai» = true) ∧
    (a=c ∧ b=d) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

theorem extra (n i l w : Nat) (h : test «rabbi-yirmeyah» n i l w) :
    (participant «shimon-bar-yochai» = true ∧
     participant «rabbi-yehudah-b-ilai» = true) ∧
    ((0<l ∧ 0<w) ↔ 3<i ∧ i<n+3) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

end Talmud.BakedPossibilities
