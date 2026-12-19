import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 27a:12. The names designate watches, including Pashḥur and Immer as two separate groups. Each keeps one share and draws equally, as detailed at 27b:1. Number watches and their six shares from zero. Division and remainder recover both indices in a consecutive numbering of the allocations. The numbering leaves the order of the lottery open. -/
namespace Talmud.FourReturningWatchesAndTheirLots
open Catalog

def words : List String := ["ת\"ר", "ארבעה", "משמרות", "עלו", "מן", "הגולה", "ואלו", "הן", "ידעיה", "[חרים]", "פשחור", "ואימר", "עמדו", "נביאים", "שביניהם"]

def context27bp1 : List String := ["וחלקום", "והעמידום", "על", "עשרים", "וארבעה", "בללום", "ונתנום", "בקלפי", "בא", "ידעיה", "ונטל", "חלקו", "וחלק", "חבריו", "שש", "בא", "[חרים]", "ונטל", "חלקו", "וחלק", "חבריו", "שש", "וכן", "פשחור", "וכן", "אימר"]
def allotted (extra : Nat) := 4 * (1+extra)
def slot (watch lot : Nat) := 6*watch + lot

def inPassage (p : Person) : Bool :=
  if p = «watch-of-jedaiah» then decide ((words.drop 8).take 1 = ["ידעיה"]) else
  if p = «watch-of-harim» then decide ((words.drop 9).take 1 = ["[חרים]"]) else
  if p = «watch-of-pashhur» then decide ((words.drop 10).take 1 = ["פשחור"]) else
  if p = «watch-of-immer» then decide ((words.drop 11).take 1 = ["ואימר"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «watch-of-jedaiah» = true ∧
     inPassage «watch-of-harim» = true ∧
     inPassage «watch-of-pashhur» = true ∧
     inPassage «watch-of-immer» = true ∧
     (words.drop 1).take 5 = ["ארבעה", "משמרות", "עלו", "מן", "הגולה"] ∧
     (words.drop 8).take 4 = ["ידעיה", "[חרים]", "פשחור", "ואימר"]) ∧
    (((context27bp1.drop 0).take 5 = ["וחלקום", "והעמידום", "על", "עשרים", "וארבעה"] ∧ (context27bp1.drop 8).take 18 = ["בא", "ידעיה", "ונטל", "חלקו", "וחלק", "חבריו", "שש", "בא", "[חרים]", "ונטל", "חלקו", "וחלק", "חבריו", "שש", "וכן", "פשחור", "וכן", "אימר"]) ∧ (allotted n = 24 ↔ n = 5)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold allotted
  omega

theorem consequence (w l : Nat) :
    (inPassage «watch-of-jedaiah» = true ∧
     inPassage «watch-of-harim» = true ∧
     inPassage «watch-of-pashhur» = true ∧
     inPassage «watch-of-immer» = true ∧
     (words.drop 1).take 5 = ["ארבעה", "משמרות", "עלו", "מן", "הגולה"] ∧
     (words.drop 12).take 3 = ["עמדו", "נביאים", "שביניהם"]) ∧
    (((context27bp1.drop 0).take 5 = ["וחלקום", "והעמידום", "על", "עשרים", "וארבעה"] ∧ (context27bp1.drop 8).take 18 = ["בא", "ידעיה", "ונטל", "חלקו", "וחלק", "חבריו", "שש", "בא", "[חרים]", "ונטל", "חלקו", "וחלק", "חבריו", "שש", "וכן", "פשחור", "וכן", "אימר"]) ∧ (w < 4 → l < 6 → slot w l < 24 ∧ slot w l / 6 = w ∧ slot w l % 6 = l)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold slot
  omega

end Talmud.FourReturningWatchesAndTheirLots
