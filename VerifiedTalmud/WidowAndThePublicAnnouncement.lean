import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 98a:5–6. Rabba son of Rava and Rav Yosef discuss a widow’s sale. Model an independent valuation as necessary for self-purchase. Without notice an ordinary sale distinguishes rules that require notice from those that do not. Rabbi Zeira reports Rav Naḥman’s ruling. Even with a public announcement, the absence of an independent assessment explains failure under either rule. -/
namespace Talmud.WidowAndThePublicAnnouncement
open Catalog

def paragraph5 : List String := ["ה\"ד", "אי", "דאכרוז", "אמאי", "לא", "עשתה", "ולא", "כלום", "אלא", "לאו", "דלא", "אכרוז", "ולעצמה", "הוא", "דלא", "עשתה", "ולא", "כלום", "הא", "לאחר", "מה", "שעשתה", "עשתה"]
def paragraph6 : List String := ["לעולם", "דאכרוז", "ודאמרי", "לה", "מאן", "שם", "ליך"]

def words : List String := paragraph5 ++ paragraph6
def context98ap3 : List String := ["שלח", "ליה", "רבה", "בריה", "דרבא", "לרב", "יוסף", "מוכרת", "שלא", "בב\"ד", "צריכה", "שבועה", "או", "אין", "צריכה", "שבועה", "ותבעי", "לך", "הכרזה"]
def context98ap4 : List String := ["אמר", "ליה", "הכרזה", "לא", "קמיבעיא", "לי", "דא\"ר", "זירא", "אמר", "רב", "נחמן", "אלמנה", "ששמה", "לעצמה", "לא", "עשתה", "ולא", "כלום"]
def works (requiresNotice announced selfSale assessed : Bool) :=
  (!requiresNotice || announced) && (!selfSale || assessed)
def inPassage (p : Person) : Bool :=
  if p = «rabba-son-of-rava» then decide ((context98ap3.drop 2).take 3 = ["רבה", "בריה", "דרבא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((context98ap3.drop 5).take 2 = ["לרב", "יוסף"]) else
  if p = «rav-zera» then decide ((context98ap4.drop 6).take 2 = ["דא\"ר", "זירא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((context98ap4.drop 8).take 3 = ["אמר", "רב", "נחמן"]) else
  false

theorem textualCase (selfSale valuation : Bool) :
    (inPassage «rabba-son-of-rava» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 1).take 7 = ["אי", "דאכרוז", "אמאי", "לא", "עשתה", "ולא", "כלום"] ∧
     (words.drop 8).take 4 = ["אלא", "לאו", "דלא", "אכרוז"] ∧
     (words.drop 18).take 5 = ["הא", "לאחר", "מה", "שעשתה", "עשתה"]) ∧
    (((context98ap4.drop 11).take 7 = ["אלמנה", "ששמה", "לעצמה", "לא", "עשתה", "ולא", "כלום"]) ∧ (works false false selfSale valuation ≠ works true false selfSale valuation ↔ selfSale = false ∨ valuation = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases selfSale <;> cases valuation <;> decide

theorem consequence (required : Bool) :
    (inPassage «rabba-son-of-rava» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 23).take 7 = ["לעולם", "דאכרוז", "ודאמרי", "לה", "מאן", "שם", "ליך"]) ∧
    (((context98ap4.drop 11).take 7 = ["אלמנה", "ששמה", "לעצמה", "לא", "עשתה", "ולא", "כלום"]) ∧ (works required true true false = false ∧ works required true false false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases required <;> decide

end Talmud.WidowAndThePublicAnnouncement
