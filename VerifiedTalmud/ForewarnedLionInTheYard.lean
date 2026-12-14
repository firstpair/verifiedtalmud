import VerifiedTalmud.Catalog
/-! 16b:12–13. Following Rabbi Elazar, atypical behaviour is classed with Goring and pays half the damage. Payment is counted in halves; Ravina’s explanation concerns the baraita, not Shmuel’s ruling. Ravina is taken as Ravina (I). It speaks of a forewarned lion, which pays in full whatever the behaviour. -/
namespace Talmud.ForewarnedLionInTheYard
open Catalog

def paragraph12 : List String := ["אלא", "דרבינא", "לאו", "אשמואל", "אתמר", "אלא", "אמתניתא", "כי", "תני", "מתניתא", "בארי", "תרבות", "ואליבא", "דר'", "אלעזר", "דאמר", "לאו", "אורחיה"]
def paragraph13 : List String := ["א\"ה", "ח\"נ", "בעי", "לשלומי", "דאייעד"]

def words : List String := paragraph12 ++ paragraph13
abbrev halves (typical forewarned : Bool) : Nat := if typical || forewarned then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 1).take 1 = ["דרבינא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 1 = ["אשמואל"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 13).take 3 = ["דר'", "אלעזר", "דאמר"]) else
  false

theorem textualCase  :
    (inPassage «ravina-(i)» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 15).take 3 = ["דאמר", "לאו", "אורחיה"]) ∧
    (halves false false = 1 ∧ halves true false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 20).take 3 = ["בעי", "לשלומי", "דאייעד"]) ∧
    (halves t true = 2) := by
  refine ⟨by decide, ?_⟩
  cases t <;> rfl

end Talmud.ForewarnedLionInTheYard
