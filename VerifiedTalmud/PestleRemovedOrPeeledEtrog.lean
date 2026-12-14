import VerifiedTalmud.Catalog
/-! 35b:14–15. The first flag marks removal of the pitam, which Rabbi Yitzḥak ben Elazar explains as its pestle-like tip; the second a peeling that removes more than the thin outer skin. The catalog entry rabbi-yitzhak-b-elazar spells the name with אליעזר; it is taken to be the same Amora. When only the thin outer skin comes off, as on a red date, it is fit. -/
namespace Talmud.PestleRemovedOrPeeledEtrog
open Catalog

def paragraph14 : List String := ["נטלה", "פטמתו:", "תנא", "ר'", "יצחק", "בן", "אלעזר", "נטלה", "בוכנתו:"]
def paragraph15 : List String := ["נקלף", "אמר", "רבא", "האי", "אתרוגא", "דאגליד", "כאהינא", "סומקא", "כשרה", "והא", "אנן", "תנן", "נקלף", "פסול", "לא", "קשיא"]

def words : List String := paragraph14 ++ paragraph15
abbrev etrogFit (pitamRemoved peeledThrough : Bool) := !pitamRemoved && !peeledThrough

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak-b-elazar» then decide ((words.drop 4).take 4 = ["יצחק", "בן", "אלעזר", "נטלה"]) else
  if p = «rava» then decide ((words.drop 10).take 3 = ["אמר", "רבא", "האי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yitzhak-b-elazar» = true ∧
     inPassage «rava» = true ∧
     (words.drop 5).take 3 = ["בן", "אלעזר", "נטלה"]) ∧
    (etrogFit true p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rabbi-yitzhak-b-elazar» = true ∧
     inPassage «rava» = true ∧
     (words.drop 14).take 4 = ["דאגליד", "כאהינא", "סומקא", "כשרה"]) ∧
    (etrogFit false false = true ∧ etrogFit false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PestleRemovedOrPeeledEtrog
