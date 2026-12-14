import VerifiedTalmud.Catalog
/-! 8a:3–4. The wild goose has external testicles and the domestic goose internal ones, yet both lay eggs. Read by testicles, the baraita predicts live birth for the wild goose, which is wrong. Rather, the criterion is the male organ: external, the female gives birth; internal, she lays eggs. The geese’s organs are internal, so both lay eggs whatever their testicles. -/
namespace Talmud.GeeseAndTheExternalOrgan
open Catalog

def paragraph3 : List String := ["איני", "והאמר", "שמואל", "אווז", "ואווז", "בר", "כלאים", "זה", "בזה", "והוינן", "בה", "מ\"ט", "אמר", "אביי", "זה", "ביציו", "מבחוץ", "וזה", "ביציו", "מבפנים", "ותרוייהו", "מטילי", "ביצים"]
def paragraph4 : List String := ["אלא", "כל", "שזכרותו", "מבחוץ", "מוליד", "מבפנים", "מטיל", "ביצים"]

def words : List String := paragraph3 ++ paragraph4
abbrev liveBirth (testiclesOutside organOutside byOrgan : Bool) : Bool := if byOrgan then organOutside else testiclesOutside

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 2 = ["והאמר", "שמואל"]) else
  if p = «abaye» then decide ((words.drop 12).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 14).take 9 = ["זה", "ביציו", "מבחוץ", "וזה", "ביציו", "מבפנים", "ותרוייהו", "מטילי", "ביצים"]) ∧
    (liveBirth true false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 23).take 5 = ["אלא", "כל", "שזכרותו", "מבחוץ", "מוליד"]) ∧
    (liveBirth t false true = false ∧ liveBirth t true true = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.GeeseAndTheExternalOrgan
