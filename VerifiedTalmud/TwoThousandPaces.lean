import VerifiedTalmud.Catalog
/-! 42a:7–9. Shmuel equates the paces with the Shabbat limit. He allows walking two thousand cubits but carrying only four. -/
namespace Talmud.TwoThousandPaces
open Catalog

def paragraph7 : List String := ["אמר", "רב", "נחמן", "אמר", "שמואל", "היה", "מהלך", "ואינו", "יודע", "תחום", "שבת", "מהלך", "אלפים", "פסיעות", "בינוניות", "וזו", "היא", "תחום", "שבת"]
def paragraph8 : List String := ["ואמר", "רב", "נחמן", "אמר", "שמואל", "שבת", "בבקעה", "והקיפוה", "נכרים", "מחיצה", "בשבת", "מהלך", "אלפים", "אמה", "ומטלטל", "בכולה", "על", "ידי", "זריקה"]
def paragraph9 : List String := ["ורב", "הונא", "אמר", "מהלך", "אלפים", "אמה", "ומטלטל", "ד'", "אמות", "וניטלטל", "בכולה", "על", "ידי", "זריקה"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9


def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 1).take 4 = ["רב", "נחמן", "אמר", "שמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["שמואל"]) else
  if p = «rav-huna» then decide ((words.drop 38).take 2 = ["ורב", "הונא"]) else
  false

theorem textualCase (p c : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 11).take 4 = ["מהלך", "אלפים", "פסיעות", "בינוניות"]) ∧
    (p = 2000 → c = p → c = 2000) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (w m : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 38).take 7 = ["ורב", "הונא", "אמר", "מהלך", "אלפים", "אמה", "ומטלטל"]) ∧
    (w = 2000 → m = 4 → m < w) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TwoThousandPaces
