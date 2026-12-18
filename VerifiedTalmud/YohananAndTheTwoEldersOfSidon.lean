import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 21b:5–7. For the standard eight-night sequence, take one step per evening in opposite directions. The two elders reported by Rabbi Yoḥanan together light nine each evening and never light equal numbers on the same evening. Each night in the decreasing sequence matches exactly its reflected night in the increasing sequence. This gives a pairing of equal counts despite the opposing directions. -/
namespace Talmud.YohananAndTheTwoEldersOfSidon
open Catalog

def paragraph5 : List String := ["ת\"ר", "מצות", "חנוכה", "נר", "איש", "וביתו", "והמהדרין", "נר", "לכל", "אחד", "ואחד", "והמהדרין", "מן", "המהדרין", "ב\"ש", "אומרים", "יום", "ראשון", "מדליק", "שמנה", "מכאן", "ואילך", "פוחת", "והולך", "וב\"ה", "אומרים", "יום", "ראשון", "מדליק", "אחת", "מכאן", "ואילך", "מוסיף", "והולך"]
def paragraph6 : List String := ["אמר", "עולא", "פליגי", "בה", "תרי", "אמוראי", "במערבא", "ר'", "יוסי", "בר", "אבין", "ור'", "יוסי", "בר", "זבידא", "חד", "אמר", "טעמא", "דב\"ש", "כנגד", "ימים", "הנכנסין", "וטעמא", "דב\"ה", "כנגד", "ימים", "היוצאין", "וחד", "אמר", "טעמא", "דב\"ש", "כנגד", "פרי", "החג", "וטעמא", "דבית", "הלל", "דמעלין", "בקדש", "ואין", "מורידין"]
def paragraph7 : List String := ["אמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "שני", "זקנים", "היו", "בצידן", "אחד", "עשה", "כב\"ש", "ואחד", "עשה", "כדברי", "ב\"ה", "זה", "נותן", "טעם", "לדבריו", "כנגד", "פרי", "החג", "וזה", "נותן", "טעם", "לדבריו", "דמעלין", "בקדש", "ואין", "מורידין"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
def decreasing (night : Nat) := 9-night
def increasing (night : Nat) := night

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 35).take 1 = ["עולא"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 76).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 81).take 1 = ["יוחנן"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((paragraph6.drop 8).take 3 = ["יוסי", "בר", "אבין"]) else
  if p = «rabbi-yose-b-zevida» then decide ((paragraph6.drop 12).take 3 = ["יוסי", "בר", "זבידא"]) else
  false

theorem textualCase (n : Nat) :
    (participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    ((inPassage «ulla» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 16).take 8 = ["יום", "ראשון", "מדליק", "שמנה", "מכאן", "ואילך", "פוחת", "והולך"] ∧
     (words.drop 26).take 8 = ["יום", "ראשון", "מדליק", "אחת", "מכאן", "ואילך", "מוסיף", "והולך"] ∧
     (words.drop 82).take 4 = ["שני", "זקנים", "היו", "בצידן"]) ∧
    (1 ≤ n → n ≤ 8 → decreasing n + increasing n = 9 ∧ decreasing n ≠ increasing n)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold decreasing increasing
  omega

theorem consequence (n m : Nat) :
    (participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    ((inPassage «ulla» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 53).take 3 = ["כנגד", "ימים", "הנכנסין"] ∧
     (words.drop 58).take 3 = ["כנגד", "ימים", "היוצאין"] ∧
     (words.drop 71).take 4 = ["דמעלין", "בקדש", "ואין", "מורידין"]) ∧
    (1 ≤ n → n ≤ 8 → (decreasing n = increasing m ↔ n + m = 9) ∧ 1 ≤ 9-n ∧ 9-n ≤ 8)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold decreasing increasing
  omega

end Talmud.YohananAndTheTwoEldersOfSidon
