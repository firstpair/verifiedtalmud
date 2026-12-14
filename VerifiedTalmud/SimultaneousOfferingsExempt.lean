import VerifiedTalmud.Catalog
/-! 7a:9–10. The first flag marks Rabbi Akiva’s view, which he supports by comparing the case to a second sin offering set aside in place of a lost one. Rabbi Elazar is taken as Rabbi Elazar ben Pedat. The second flag says the two offerings were slaughtered at the same time. -/
namespace Talmud.SimultaneousOfferingsExempt
open Catalog

def paragraph9 : List String := ["א\"ר", "עקיבא", "הא", "זה", "למה", "דומה"]
def paragraph10 : List String := ["אמר", "ר'", "אלעזר", "כי", "א\"ר", "עקיבא", "בבת", "אחת", "אבל", "בזה", "אחר", "זה", "לא", "אמר", "רבי", "עקיבא"]

def words : List String := paragraph9 ++ paragraph10
abbrev exemptsOther (akivaView together : Bool) := akivaView && together

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 19).take 3 = ["אמר", "רבי", "עקיבא"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 8).take 2 = ["אלעזר", "כי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 2).take 4 = ["הא", "זה", "למה", "דומה"]) ∧
    (exemptsOther false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 12).take 7 = ["בבת", "אחת", "אבל", "בזה", "אחר", "זה", "לא"]) ∧
    (exemptsOther true t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.SimultaneousOfferingsExempt
