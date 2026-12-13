import VerifiedTalmud.Catalog
/-! 88b:1. The claimant Rav Shmuel bar Abba is distinct from Shmuel, the authority cited by Rav Yehuda. In the inquiry from Rav Hoshaya through Rav Yehuda to the cited source, only the last slot contains Shmuel. With times measured in distinct discrete slots, Shmuel’s case requires an intervening death of the wife between sale and the husband’s death. A sale in his lifetime alone does not give both inequalities. -/
namespace Talmud.TheReportToHoshayaAboutTheSale
open Catalog

def words : List String := ["אזל", "רב", "שמואל", "בר", "אבא", "קמיה", "דרבי", "ירמיה", "בר", "אבא", "אוקמיה", "בנכסי", "אזל", "ר'", "אבא", "אמרה", "למילתא", "קמיה", "דרב", "הושעיא", "אזל", "רב", "הושעיא", "אמרה", "קמיה", "דרב", "יהודה", "א\"ל", "הכי", "אמר", "שמואל", "האשה", "שמכרה", "בנכסי", "מלוג", "בחיי", "בעלה", "ומתה", "הבעל", "מוציא", "מיד", "הלקוחות"]

def chain : List Person := [«rav-hoshaya», «rav-yehudah-b-yechezkel», «shmuel-(amora)»]
def applies (sale wifeDeath husbandDeath : Nat) := sale < wifeDeath ∧ wifeDeath < husbandDeath

def inPassage (p : Person) : Bool :=
  if p = «rav-shmuel-b-abba» then decide ((words.drop 1).take 4 = ["רב", "שמואל", "בר", "אבא"]) else
  if p = «rav-hoshaya» then decide ((words.drop 21).take 2 = ["רב", "הושעיא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 25).take 2 = ["דרב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 2).take 1 = ["שמואל"]) else
  false

theorem textualCase  :
    (inPassage «rav-shmuel-b-abba» = true ∧
     inPassage «rav-hoshaya» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 20).take 7 = ["אזל", "רב", "הושעיא", "אמרה", "קמיה", "דרב", "יהודה"] ∧
     (words.drop 28).take 3 = ["הכי", "אמר", "שמואל"]) ∧
    («rav-shmuel-b-abba» ∉ chain ∧ (∀ i, chain[i]? = some «shmuel-(amora)» ↔ i = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide,?_⟩
  intro i
  by_cases h : i < 3
  · have t : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases t with rfl|rfl|rfl <;> decide
  · rw [List.getElem?_eq_none (by simp [chain]; omega)]
    simp
    omega

theorem consequence (s h : Nat) :
    (inPassage «rav-shmuel-b-abba» = true ∧
     inPassage «rav-hoshaya» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 31).take 11 = ["האשה", "שמכרה", "בנכסי", "מלוג", "בחיי", "בעלה", "ומתה", "הבעל", "מוציא", "מיד", "הלקוחות"]) ∧
    ((∃ w, applies s w h) ↔ s+2 ≤ h) := by
  refine ⟨by decide, ?_⟩
  unfold applies
  constructor
  · rintro ⟨w,a,b⟩
    omega
  · intro h
    exact ⟨s+1, by omega, by omega⟩

end Talmud.TheReportToHoshayaAboutTheSale
