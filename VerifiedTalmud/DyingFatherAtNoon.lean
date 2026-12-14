import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 98a:8–9. The first flag records that the father died after midday; the second that the son was registered with him. Only then is the animal brought as a Passover offering. The father was dying at midday, so midday did not fix the obligation on him. -/
namespace Talmud.DyingFatherAtNoon
open Catalog

def paragraph8 : List String := ["אביי", "אמר", "לצדדין", "קתני", "מת", "אחר", "חצות", "בנו", "ממונה", "עמו", "יביאנו", "לשום", "פסח", "מת", "קודם", "חצות", "אין", "בנו", "ממונה", "עמו", "יביאנו", "לשום", "שלמים"]
def paragraph9 : List String := ["רב", "שרביא", "אמר", "לעולם", "דמית", "לאחר", "חצות", "וכגון", "שהיה", "אביו", "גוסס", "בחצות"]

def words : List String := paragraph8 ++ paragraph9
abbrev bringAsPesach (diedAfterNoon sonRegistered : Bool) := diedAfterNoon && sonRegistered
abbrev obligatedAtNoon (aliveAtNoon dyingAtNoon : Bool) := aliveAtNoon && !dyingAtNoon

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 3 = ["אביי", "אמר", "לצדדין"]) else
  if p = «rav-sherevya» then decide ((words.drop 23).take 3 = ["רב", "שרביא", "אמר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-sherevya» = true ∧
     (words.drop 4).take 9 = ["מת", "אחר", "חצות", "בנו", "ממונה", "עמו", "יביאנו", "לשום", "פסח"]) ∧
    (bringAsPesach true true = true ∧ bringAsPesach false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-sherevya» = true ∧
     (words.drop 30).take 5 = ["וכגון", "שהיה", "אביו", "גוסס", "בחצות"]) ∧
    (obligatedAtNoon true true = false ∧ obligatedAtNoon a false = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.DyingFatherAtNoon
