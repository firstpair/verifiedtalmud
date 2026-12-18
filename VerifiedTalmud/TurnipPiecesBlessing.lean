import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 39a:8–10. A true value means the blessing for produce of the ground. The flag marks pieces cut large. The flag marks a dish with much flour. Rav Ḥisda’s praise of beet stew is quoted from the next paragraph and not modeled. -/
namespace Talmud.TurnipPiecesBlessing
open Catalog

def paragraph8 : List String := ["אמר", "ר'", "זירא", "כי", "הוינן", "בי", "רב", "הונא", "אמר", "לן", "הני", "גרגלידי", "דלפתא", "פרמינהו", "פרימא", "רבא", "בפה\"א", "פרימא", "זוטא", "שהכל", "נהיה", "בדברו", "וכי", "אתאן", "לבי", "רב", "יהודה", "אמר", "לן", "אידי", "ואידי", "בפה\"א", "והאי", "דפרמינהו", "טפי", "כי", "היכי", "דנמתיק", "טעמיה"]
def paragraph9 : List String := ["אמר", "רב", "אשי", "כי", "הוינן", "בי", "רב", "כהנא", "אמר", "לן", "תבשילא", "דסלקא", "דלא", "מפשו", "בה", "קמחא", "בורא", "פרי", "האדמה", "דלפתא", "דמפשו", "בה", "קמחא", "טפי", "בורא", "מיני", "מזונות", "והדר", "אמר", "אידי", "ואידי", "בורא", "פרי", "האדמה", "והאי", "דשדי", "בה", "קמחא", "טפי", "לדבוקי", "בעלמא", "עבדי", "לה"]
def paragraph10 : List String := ["אמר", "רב", "חסדא", "תבשיל", "של", "תרדין", "יפה", "ללב", "וטוב", "לעינים", "וכ\"ש", "לבני", "מעים", "אמר", "אביי", "והוא", "דיתיב", "אבי", "תפי", "ועביד", "תוך", "תוך"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev hunaGround (large : Bool) := large
abbrev yehudaGround (_large : Bool) := true
abbrev earlierGround (muchFlour : Bool) := !muchFlour
abbrev laterGround (_muchFlour : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 2).take 1 = ["זירא"]) else
  if p = «rav-huna» then decide ((words.drop 6).take 2 = ["רב", "הונא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 25).take 2 = ["רב", "יהודה"]) else
  if p = «rav-ashi» then decide ((words.drop 41).take 1 = ["אשי"]) else
  if p = «rav-chisda» then decide ((words.drop 84).take 1 = ["חסדא"]) else
  if p = «abaye» then decide ((words.drop 96).take 1 = ["אביי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((paragraph9.drop 6).take 2 = ["רב", "כהנא"]) else
  false

theorem textualCase (l : Bool) :
    (participant «rav-kahana-unspecified-bavli» = true) ∧
    ((inPassage «rav-zera» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 14).take 2 = ["פרימא", "רבא"] ∧
     (words.drop 17).take 5 = ["פרימא", "זוטא", "שהכל", "נהיה", "בדברו"] ∧
     (words.drop 29).take 2 = ["אידי", "ואידי"]) ∧
    (hunaGround l ≠ yehudaGround l ↔ l = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (m : Bool) :
    (participant «rav-kahana-unspecified-bavli» = true) ∧
    ((inPassage «rav-zera» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 51).take 7 = ["דלא", "מפשו", "בה", "קמחא", "בורא", "פרי", "האדמה"] ∧
     (words.drop 68).take 5 = ["אידי", "ואידי", "בורא", "פרי", "האדמה"] ∧
     (words.drop 88).take 4 = ["יפה", "ללב", "וטוב", "לעינים"]) ∧
    (earlierGround m = laterGround m ↔ m = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TurnipPiecesBlessing
