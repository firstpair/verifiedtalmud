import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 16a:2–3. The first flag marks food fit for the animal. The second applies Rabbi Tarfon’s rule to the courtyard of the injured party. For Rabbi Tarfon even atypical damage in the injured party’s courtyard is paid in full, so unfit food would be paid in full too, against the mishna’s limit. Rav Kahana, who reports the exchange, has namesakes and is left unnamed. -/
namespace Talmud.ToothAndRabbiTarfon
open Catalog

def paragraph2 : List String := ["אמר", "רב", "כהנא", "אמריתה", "לשמעתא", "קמיה", "דרב", "זביד", "מנהרדעא", "ואמר", "לי", "מי", "מצית", "מוקמת", "לה", "כולה", "כרבי", "טרפון", "הקתני", "השן", "מועדת", "לאכול", "את", "הראוי", "לה", "ראוי", "לה", "אין", "שאין", "ראוי", "לה", "לא"]
def paragraph3 : List String := ["ואי", "ר'", "טרפון", "האמר", "משונה", "קרן", "בחצר", "הניזק", "נזק", "שלם", "משלם"]

def words : List String := paragraph2 ++ paragraph3
abbrev fullPayment (fitFood tarfonView : Bool) := fitFood || tarfonView

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid-of-nehardea» then decide ((words.drop 6).take 3 = ["דרב", "זביד", "מנהרדעא"]) else
  if p = «rabbi-tarfon» then decide ((words.drop 16).take 2 = ["כרבי", "טרפון"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-zevid-of-nehardea» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     (words.drop 19).take 6 = ["השן", "מועדת", "לאכול", "את", "הראוי", "לה"]) ∧
    (fullPayment true t = true ∧ fullPayment false false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-zevid-of-nehardea» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     (words.drop 36).take 7 = ["משונה", "קרן", "בחצר", "הניזק", "נזק", "שלם", "משלם"]) ∧
    (fullPayment false true = true ∧ fullPayment f true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ToothAndRabbiTarfon
