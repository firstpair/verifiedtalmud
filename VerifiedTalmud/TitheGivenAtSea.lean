import VerifiedTalmud.Catalog
/-! 11b:1–2. The portion is one tenth of what will be measured; the examples take one hundred and thirty measures. The flags record whether the recipients stood beside the field and whether they acquired the tithe. They were on the ship and still acquired, so a courtyard acquires without its owner standing beside it. -/
namespace Talmud.TitheGivenAtSea
open Catalog

def paragraph1 : List String := ["ומקומו", "מושכר", "לו", "ועישור", "אחר", "שאני", "עתיד", "למוד", "נתון", "לעקיבא", "בן", "יוסף", "כדי", "שיזכה", "בו", "לעניים", "ומקומו", "מושכר", "לו"]
def paragraph2 : List String := ["וכי", "רבי", "יהושע", "ורבי", "עקיבא", "בצד", "שדהו", "של", "רבן", "גמליאל", "היו", "עומדין"]

def words : List String := paragraph1 ++ paragraph2
abbrev tenth (measured : Nat) := measured / 10
abbrev abbaInfers (stoodBeside acquired : Bool) := !stoodBeside && acquired

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 9).take 3 = ["לעקיבא", "בן", "יוסף"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 20).take 2 = ["רבי", "יהושע"]) else
  if p = «rabban-gamliel» then decide ((words.drop 27).take 2 = ["רבן", "גמליאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 3).take 13 = ["ועישור", "אחר", "שאני", "עתיד", "למוד", "נתון", "לעקיבא", "בן", "יוסף", "כדי", "שיזכה", "בו", "לעניים"]) ∧
    (tenth 100 = 10 ∧ tenth 30 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 24).take 7 = ["בצד", "שדהו", "של", "רבן", "גמליאל", "היו", "עומדין"]) ∧
    (abbaInfers b a = true ↔ b = false ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases a <;> decide

end Talmud.TitheGivenAtSea
