import VerifiedTalmud.Catalog
/-! 17b:12. The flags mark an offspring and that its mother bears the name burnt offering. Only then could it be offered. The Rabbi Elazar of the baraita is left unnamed as ambiguous. Same flags. Without the mother’s name, the offspring are not offered. -/
namespace Talmud.OffspringNamedForTheMother
open Catalog

def words : List String := ["דמהו", "דתימא", "כי", "קאמר", "רבי", "אלעזר", "עולה", "דאיכא", "שם", "עולה", "על", "אמו", "אבל", "הני", "ולדות", "לא", "קרבי", "קמ\"ל"]

abbrev offered (offspring motherNamedBurnt : Bool) : Bool := offspring && motherNamedBurnt

theorem textualCase (o m : Bool) :
    ((words.drop 6).take 6 = ["עולה", "דאיכא", "שם", "עולה", "על", "אמו"]) ∧
    (offered o m = true → m = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases m <;> decide

theorem consequence (o : Bool) :
    ((words.drop 12).take 5 = ["אבל", "הני", "ולדות", "לא", "קרבי"]) ∧
    (offered o false = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.OffspringNamedForTheMother
