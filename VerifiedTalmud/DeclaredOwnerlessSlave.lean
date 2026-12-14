import VerifiedTalmud.Catalog
/-! 40a:11–12. The flag records that the person who renounced him is alive to write a bill of manumission. The printed wording is modeled by its reasoning, that the residual prohibition does not pass to an heir. The flag records that the report was phrased in the language of manumission. -/
namespace Talmud.DeclaredOwnerlessSlave
open Catalog

def paragraph11 : List String := ["איכא", "דאמרי", "אמר", "אמימר", "המפקיר", "עבדו", "ומת", "אותו", "העבד", "אין", "לו", "תקנה", "מאי", "טעמא", "גופיה", "לא", "קני", "ליה", "איסורא", "הוא", "דאיכא", "גביה", "ואיסורא", "לבריה", "לא", "מורית", "א\"ל", "רב", "אשי", "לאמימר", "והא", "כי", "אתא", "רב", "דימי", "א\"ר", "יוחנן"]
def paragraph12 : List String := ["דרב", "דימי", "טעותא", "היא", "א\"ל", "מאי", "טעותא", "דלא", "אמרה", "בלשון", "שחרור", "הא", "אמרה", "בלשון", "שחרור", "הכי", "נמי", "א\"ל", "אנא", "כדרב", "שמואל", "בר", "יהודה", "סבירא", "לי"]

def words : List String := paragraph11 ++ paragraph12
abbrev remedy (ownerAlive : Bool) := ownerAlive
abbrev mistaken (freedomWording : Bool) := !freedomWording

def inPassage (p : Person) : Bool :=
  if p = «amemar» then decide ((words.drop 2).take 2 = ["אמר", "אמימר"]) else
  if p = «rav-ashi» then decide ((words.drop 27).take 2 = ["רב", "אשי"]) else
  if p = «rav-dimi» then decide ((words.drop 33).take 2 = ["רב", "דימי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 36).take 1 = ["יוחנן"]) else
  if p = «rav-shmuel-b-yehudah» then decide ((words.drop 57).take 3 = ["שמואל", "בר", "יהודה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-shmuel-b-yehudah» = true ∧
     (words.drop 4).take 8 = ["המפקיר", "עבדו", "ומת", "אותו", "העבד", "אין", "לו", "תקנה"]) ∧
    (remedy a = false ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (f : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-shmuel-b-yehudah» = true ∧
     (words.drop 44).take 4 = ["דלא", "אמרה", "בלשון", "שחרור"]) ∧
    (mistaken f = true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.DeclaredOwnerlessSlave
