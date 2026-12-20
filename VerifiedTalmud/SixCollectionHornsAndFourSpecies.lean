import VerifiedTalmud.Catalog
/-! 107b:19. Compare Ze’eiri’s three small and large pairs, associated with Rabbi Yehuda HaNasi’s view, with bar Padda’s bulls and rams and two further animal categories in the continuation. The continuation adds lambs and goats, then surpluses and the ma’a. Give each of the final two monetary headings at most one place and test whether either could be omitted. -/
namespace Talmud.SixCollectionHornsAndFourSpecies
open Catalog

def words : List String := ["ובר", "פדא", "אמר", "כנגד", "הפרים", "והאילים"]
def context107bp18 : List String := ["וזעירי", "אמר", "כנגד", "פר", "ועגל", "איל", "וכבש", "גדי", "ושעיר", "ורבי", "היא", "דאמר", "קטן", "והביא", "גדול", "לא", "יצא"]
def context108ap1 : List String := ["והכבשים", "והשעירים", "והמותרות", "והמעה"]


def horns (animalCategories additional : Nat) := animalCategories + additional

def inPassage (p : Person) : Bool :=
  if p = «bar-padda» then decide ((words.drop 0).take 2 = ["ובר", "פדא"]) else
  if p = «zeiri» then decide ((context107bp18.drop 0).take 9 = ["וזעירי", "אמר", "כנגד", "פר", "ועגל", "איל", "וכבש", "גדי", "ושעיר"]) else
  if p = «rabi» then decide ((context107bp18.drop 9).take 2 = ["ורבי", "היא"]) else
  false

theorem contrast (extra : Nat) :
    (inPassage «bar-padda» = true ∧
     inPassage «zeiri» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 3).take 3 = ["כנגד", "הפרים", "והאילים"]) ∧
    (horns (3*2) 0 = horns 4 extra ↔ extra = 2) := by
  refine ⟨by decide, ?_⟩
  unfold horns
  omega

theorem money (surplus coin : Nat) :
    (inPassage «bar-padda» = true ∧
     (context108ap1.drop 0).take 4 = ["והכבשים", "והשעירים", "והמותרות", "והמעה"] ∧
     (words.drop 0).take 6 = ["ובר", "פדא", "אמר", "כנגד", "הפרים", "והאילים"]) ∧
    (surplus ≤ 1 → coin ≤ 1 → (horns 4 (surplus + coin) = 6 ↔ surplus = 1 ∧ coin = 1)) := by
  refine ⟨by decide, ?_⟩
  unfold horns
  omega

end Talmud.SixCollectionHornsAndFourSpecies
