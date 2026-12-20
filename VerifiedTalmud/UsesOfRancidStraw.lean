import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 30a:14. In the reading of Rav Kahana’s inference under Rabbi Yehuda, ordinary straw could be fodder and spoiled straw could still be mixed with clay. Eliminate both alternatives to isolate the intended fuel. For spoiled straw, thorns remove the clay use. Under these assumptions the restrictive reading and the permissive reading associated with Rabbi Shimon then agree about this pile. -/
namespace Talmud.UsesOfRancidStraw
open Catalog

def words : List String := ["תבנא", "סריא", "הא", "חזי", "לטינא", "דאית", "ביה", "קוצים:"]
def context30ap13 : List String := ["איכא", "דמתני", "לה", "אסיפא", "אבל", "לא", "בעצים", "שבמוקצה", "אמר", "רב", "כהנא", "זאת", "אומרת", "אין", "מתחילין", "באוצר", "תחלה", "מני", "רבי", "יהודה", "היא", "דאית", "ליה", "מוקצה", "אימא", "רישא", "מתחילין", "בערמת", "התבן", "אתאן", "לר\"ש", "דלית", "ליה", "מוקצה", "התם", "בתבנא", "סריא"]


def alternative (spoiled thorny : Bool) := !spoiled || !thorny
def available (strict spoiled thorny : Bool) := !strict || !alternative spoiled thorny

def inPassage (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((context30ap13.drop 8).take 3 = ["אמר", "רב", "כהנא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context30ap13.drop 18).take 3 = ["רבי", "יהודה", "היא"]) else
  if p = «shimon-bar-yochai» then decide ((context30ap13.drop 30).take 1 = ["לר\"ש"]) else
  false

theorem clay (spoiled thorny : Bool) :
    (inPassage «rav-kahana-unspecified-bavli» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 5 = ["תבנא", "סריא", "הא", "חזי", "לטינא"]) ∧
    (alternative spoiled thorny = false ↔ spoiled = true ∧ thorny = true) := by
  refine ⟨by decide, ?_⟩
  cases spoiled <;> cases thorny <;> decide

theorem thorns (thorny : Bool) :
    (inPassage «rav-kahana-unspecified-bavli» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (context30ap13.drop 26).take 3 = ["מתחילין", "בערמת", "התבן"] ∧
     (words.drop 5).take 3 = ["דאית", "ביה", "קוצים:"]) ∧
    (available true true thorny = available false true thorny ↔ thorny = true) := by
  refine ⟨by decide, ?_⟩
  cases thorny <;> decide

end Talmud.UsesOfRancidStraw
