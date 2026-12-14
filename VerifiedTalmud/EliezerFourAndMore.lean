import VerifiedTalmud.Catalog
/-! 8a:1. Four rulings belong to the order of Teharot, a number the text writes as a numeral letter. Let o count rulings elsewhere. The ruling about a minor’s refusal lies outside Teharot, so the count elsewhere is not zero. -/
namespace Talmud.EliezerFourAndMore
open Catalog

def words : List String := ["מלמדין", "את", "הקטנה", "שתמאן", "בו", "ואמר", "רב", "יהודה", "אמר", "שמואל", "הלכה", "כר'", "אליעזר", "כי", "אמר", "שמואל", "הלכה", "כר'", "אליעזר", "בד'", "בסדר", "טהרות", "אבל", "בשאר", "סדרים", "איכא", "טובא"]

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 7).take 1 = ["יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 9).take 1 = ["שמואל"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 12).take 1 = ["אליעזר"]) else
  false

theorem textualCase (o : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 20).take 7 = ["בסדר", "טהרות", "אבל", "בשאר", "סדרים", "איכא", "טובא"]) ∧
    (0 < o → 4 < 4 + o) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (t o : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 5 = ["מלמדין", "את", "הקטנה", "שתמאן", "בו"]) ∧
    (t = 4 + o → (t = 4 ↔ o = 0)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.EliezerFourAndMore
