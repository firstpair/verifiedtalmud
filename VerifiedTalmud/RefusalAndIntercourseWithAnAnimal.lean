import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 59b:5–6. The first flag says she refused her husband, the second that she had only atypical intercourse with him. Rabbi Zeira says Rav meant a minor who refused after atypical intercourse only. The first flag says the act was with an animal, the second that it was with a man. Intercourse with an animal is like an accidental tearing, so she remains fit for the priesthood. -/
namespace Talmud.RefusalAndIntercourseWithAnAnimal
open Catalog

def paragraph5 : List String := ["אלא", "אמר", "רבי", "זירא", "בממאנת"]
def paragraph6 : List String := ["אמר", "רב", "שימי", "בר", "חייא", "נבעלה", "לבהמה", "כשרה", "לכהונה", "תניא", "נמי", "הכי", "נבעלה", "למי", "שאינו", "איש", "אע\"פ", "שבסקילה", "כשרה", "לכהונה"]

def words : List String := paragraph5 ++ paragraph6
abbrev disqualified (refused atypicalOnly : Bool) : Bool := refused && atypicalOnly
abbrev fitForPriest (withAnimal withMan : Bool) : Bool := !withMan || (withAnimal && !withMan)

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 2).take 2 = ["רבי", "זירא"]) else
  if p = «rav-shimi-b-hiyya» then decide ((words.drop 6).take 4 = ["רב", "שימי", "בר", "חייא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-shimi-b-hiyya» = true ∧
     (words.drop 0).take 5 = ["אלא", "אמר", "רבי", "זירא", "בממאנת"]) ∧
    (disqualified true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-shimi-b-hiyya» = true ∧
     (words.drop 10).take 4 = ["נבעלה", "לבהמה", "כשרה", "לכהונה"]) ∧
    (fitForPriest true false = true ∧ fitForPriest a false = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.RefusalAndIntercourseWithAnAnimal
