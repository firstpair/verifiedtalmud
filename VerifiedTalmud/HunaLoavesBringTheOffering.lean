import VerifiedTalmud.Catalog
/-! 81b:2–3. The first flag marks a vow of loaves, the second a thanks offering vowed from tithe money. Rav Huna holds he brings the thanks offering and its loaves, since loaves alone are never offered. When he said the offering is from tithe money, the loaves he vowed are for another’s offering, so his vow does not bring a new offering of his own. -/
namespace Talmud.HunaLoavesBringTheOffering
open Catalog

def paragraph2 : List String := ["גמ׳", "אמר", "רב", "הונא", "האומר", "הרי", "עלי", "לחמי", "תודה", "מביא", "תודה", "ולחמה", "מאי", "טעמא", "מידע", "ידע", "האי", "גברא", "דלחם", "בלא", "תודה", "לא", "איקריב", "והאי", "תודה", "ולחמה", "קאמר", "והאי", "דקאמר", "לחמי", "תודה", "סוף", "מילתא", "נקט"]
def paragraph3 : List String := ["תנן", "תודה", "מן", "המעשר", "ולחמה", "מן", "החולין", "יביא", "כמה", "שנדר", "ואמאי", "כיון", "דאמר", "לחמה", "מן", "החולין", "יביא", "היא", "ולחמה", "מן", "החולין"]

def words : List String := paragraph2 ++ paragraph3
abbrev bringsOffering (saidLoaves titheOffering : Bool) : Bool := saidLoaves && !titheOffering

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 1).take 3 = ["אמר", "רב", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     (words.drop 4).take 8 = ["האומר", "הרי", "עלי", "לחמי", "תודה", "מביא", "תודה", "ולחמה"]) ∧
    (bringsOffering true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 41).take 3 = ["יביא", "כמה", "שנדר"]) ∧
    (bringsOffering l true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.HunaLoavesBringTheOffering
