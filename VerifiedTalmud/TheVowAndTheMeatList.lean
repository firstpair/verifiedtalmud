import VerifiedTalmud.Catalog
/-! 54b:2. In the comparison introduced by the question about Rabbi Akiva, the six named restrictions leave precisely fish and locusts outside the vow’s scope among these eight items. Any proposed classification putting birds and fish together must contradict at least one explicit outcome in the cited list. -/
namespace Talmud.TheVowAndTheMeatList
open Catalog

def words : List String := ["מאן", "תנא", "דפליג", "עליה", "דרבי", "עקיבא", "רבן", "שמעון", "בן", "גמליאל", "היא", "דתניא", "הנודר", "מן", "הבשר", "אסור", "בכל", "מיני", "בשר", "ואסור", "בראש", "וברגלים", "ובקנה", "ובכבד", "ובלב", "ובעופות", "ומותר", "בבשר", "דגים", "וחגבים"]

inductive Item where | head | feet | windpipe | liver | heart | birds | fish | locusts deriving DecidableEq
def excluded (x : Item) := decide (x = .fish ∨ x = .locusts)
def forbidden : Item → Bool
  | .head | .feet | .windpipe | .liver | .heart | .birds => true
  | _ => false

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 6).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  if p = «rabbi-akiva» then decide ((words.drop 4).take 2 = ["דרבי", "עקיבא"]) else
  false

theorem textualCase (x : Item) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 19).take 11 = ["ואסור", "בראש", "וברגלים", "ובקנה", "ובכבד", "ובלב", "ובעופות", "ומותר", "בבשר", "דגים", "וחגבים"]) ∧
    (forbidden x = false ↔ excluded x = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (f : Item → Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 25).take 5 = ["ובעופות", "ומותר", "בבשר", "דגים", "וחגבים"]) ∧
    (f .birds = f .fish → ¬ (∀ x, f x = forbidden x)) := by
  refine ⟨by decide, ?_⟩
  intro same h
  rw [h,h] at same
  contradiction

end Talmud.TheVowAndTheMeatList
