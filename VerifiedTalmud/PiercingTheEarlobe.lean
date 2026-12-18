import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 21b:7. The first flag says the ruling follows Yudan, the second that the upper ear is pierced. As Rabbi Elazar (the Amora Rabbi Elazar ben Pedat) reports, Yudan the Distinguished taught that one pierces only the earlobe, which leaves no blemish. The first flag says the slave is a priest, the second that the piercing is in the earlobe. The Rabbis pierce the upper ear, which blemishes, so a priest is not pierced; on Yudan’s view the lobe is pierced and even a priest may be. -/
namespace Talmud.PiercingTheEarlobe
open Catalog

def words : List String := ["אמר", "רבי", "אלעזר", "יודן", "בריבי", "היה", "דורש", "כשהן", "רוצעים", "אין", "רוצעים", "אלא", "במילתא", "וחכ\"א", "אין", "עבד", "עברי", "כהן", "נרצע", "מפני", "שנעשה", "בעל", "מום", "וא\"ת", "במילתא", "הם", "רוצעים", "היאך", "עבד", "עברי", "כהן", "יעשה", "בעל", "מום", "הא", "אין", "נרצע", "אלא", "בגובה", "של", "אזן", "במאי", "קמיפלגי"]

abbrev mayPierce (priest atLobe : Bool) : Bool := !priest || atLobe
abbrev blemished (followsYudan upperEar : Bool) : Bool := !followsYudan && upperEar

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 0).take 4 = ["אמר", "רבי", "אלעזר", "יודן"]) else
  false


def participant (p : Person) : Bool :=
  if p = «yudan-the-distinguished» then decide ((words.drop 3).take 2 = ["יודן", "בריבי"]) else
  false

theorem textualCase (u : Bool) :
    (participant «yudan-the-distinguished» = true) ∧
    ((inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 7).take 6 = ["כשהן", "רוצעים", "אין", "רוצעים", "אלא", "במילתא"]) ∧
    (blemished true u = false ∧ blemished false true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (p a : Bool) :
    (participant «yudan-the-distinguished» = true) ∧
    ((inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 14).take 9 = ["אין", "עבד", "עברי", "כהן", "נרצע", "מפני", "שנעשה", "בעל", "מום"]) ∧
    (mayPierce p a = false ↔ p = true ∧ a = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> cases a <;> decide

end Talmud.PiercingTheEarlobe
