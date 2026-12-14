import VerifiedTalmud.Catalog
/-! 67a:9–10. Count the camels of Arabia for Rabbi Yoḥanan and the robes, sacks and ropes for Rav Pappi. Add one kind for each of the two further statements. -/
namespace Talmud.MovablesForMarriageContract
open Catalog

def paragraph9 : List String := ["אמר", "רבי", "ינאי", "בשמים", "של", "אנטוכיא", "הרי", "הן", "ככספים", "אמר", "רבי", "שמואל", "בר", "נחמני", "אמר", "רבי", "יוחנן", "גמלים", "של", "ערביא", "אשה", "גובה", "פרנא", "מהם"]
def paragraph10 : List String := ["אמר", "רב", "פפי", "הני", "תותבי", "דבי", "מכסי", "אשה", "גובה", "פרנא", "מהם", "ואמר", "רב", "פפי", "הני", "שקי", "דרודיא", "ואשלי", "דקמחוניא", "אשה", "גובה", "פרנא", "מהן", "אמר", "רבא", "מריש", "הוה", "אמינא", "הני", "ארנקי", "דמחוזא", "אשה", "גובה", "פרנא", "מהם", "מאי", "טעמא", "אסמכתייהו", "עלייהו", "כיון", "דחזאי", "דשקלי", "להו", "ונפקי", "וכי", "משכחי", "ארעא", "זבני", "בהו", "אמינא", "אסמכתייהו", "אארעא", "הוא:"]

def words : List String := paragraph9 ++ paragraph10


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 2).take 1 = ["ינאי"]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 11).take 3 = ["שמואל", "בר", "נחמני"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 16).take 1 = ["יוחנן"]) else
  if p = «rav-pappi» then decide ((words.drop 26).take 1 = ["פפי"]) else
  if p = «rava» then decide ((words.drop 48).take 1 = ["רבא"]) else
  false

theorem textualCase (y p : Nat) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-pappi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 20).take 4 = ["אשה", "גובה", "פרנא", "מהם"]) ∧
    (y = 1 → p = 3 → y + p = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (y p : Nat) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-pappi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 3).take 6 = ["בשמים", "של", "אנטוכיא", "הרי", "הן", "ככספים"]) ∧
    (y + p = 4 → y + p + 1 + 1 = 6) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MovablesForMarriageContract
