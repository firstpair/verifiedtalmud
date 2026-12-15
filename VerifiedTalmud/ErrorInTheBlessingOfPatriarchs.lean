import VerifiedTalmud.Catalog
/-! 34b:13–14. The mishna says an error in prayer is a bad omen, and the Gemara asks which blessing is meant. The first flag is an error; the second that it is in the blessing of the Patriarchs. In the name of one of the school of Rabbi: in the blessing of the Patriarchs. Rabbi Ḥiyya is left unnamed, as the passage does not settle which Sage of that name reports Rav Safra. -/
namespace Talmud.ErrorInTheBlessingOfPatriarchs
open Catalog

def paragraph13 : List String := ["גמ׳", "אהייא"]
def paragraph14 : List String := ["א\"ר", "חייא", "אמר", "רב", "ספרא", "משום", "חד", "דבי", "רבי", "באבות"]

def words : List String := paragraph13 ++ paragraph14
abbrev badOmen (erred inAvot : Bool) : Bool := erred && inAvot

def inPassage (p : Person) : Bool :=
  if p = «rav-safra» then decide ((words.drop 5).take 2 = ["רב", "ספרא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-safra» = true ∧
     (words.drop 1).take 1 = ["אהייא"]) ∧
    (badOmen true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav-safra» = true ∧
     (words.drop 11).take 1 = ["באבות"]) ∧
    (badOmen e true = e ∧ badOmen true false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ErrorInTheBlessingOfPatriarchs
