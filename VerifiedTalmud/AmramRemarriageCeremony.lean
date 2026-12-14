import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 12a:13. The first flag marks a remarriage, the second a full marriage ceremony. Count Aaron and Miriam as one each. -/
namespace Talmud.AmramRemarriageCeremony
open Catalog

def words : List String := ["ויקח", "ויחזור", "מיבעי", "ליה", "א\"ר", "יהודה", "בר", "זבינא", "שעשה", "לו", "מעשה", "ליקוחין", "הושיבה", "באפריון", "ואהרן", "ומרים", "מרקדין", "לפניה", "ומלאכי", "השרת", "אמרו", "(תהלים", "קיג,", "ט)", "אם", "הבנים", "שמחה"]

abbrev wordFits (remarriage ceremony : Bool) := !remarriage || ceremony

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-zevina» then decide ((words.drop 5).take 3 = ["יהודה", "בר", "זבינא"]) else
  if p = «aaron» then decide ((words.drop 14).take 1 = ["ואהרן"]) else
  if p = «miriam» then decide ((words.drop 15).take 1 = ["ומרים"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yehudah-b-zevina» = true ∧
     inPassage «aaron» = true ∧
     inPassage «miriam» = true ∧
     (words.drop 0).take 4 = ["ויקח", "ויחזור", "מיבעי", "ליה"]) ∧
    (wordFits true c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a m : Nat) :
    (inPassage «rabbi-yehudah-b-zevina» = true ∧
     inPassage «aaron» = true ∧
     inPassage «miriam» = true ∧
     (words.drop 14).take 4 = ["ואהרן", "ומרים", "מרקדין", "לפניה"]) ∧
    (a = 1 → m = 1 → a + m = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AmramRemarriageCeremony
