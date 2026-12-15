import VerifiedTalmud.Catalog
/-! 176a:15. The flags mark a guarantee given while the debtor was being strangled and a report that Rabbi Yishmael disagreed there too. Outside that case Rabbi Yishmael (ben Elisha, the Tanna) disagrees with ben Nannas and lets the creditor collect from the guarantor’s unsold property; the question is whether he agrees with ben Nannas in the strangling case. Rabbi Yishmael disagreed even in the strangling case, so the creditor collects there too. Rabbi Yaakov is left unnamed: plain רבי יעקב is not settled. -/
namespace Talmud.RabbiYishmaelAndTheStrangledDebtor
open Catalog

def words : List String := ["איבעיא", "להו", "בחנוק", "מה", "לי", "אמר", "רבי", "ישמעאל", "תא", "שמע", "דאמר", "ר'", "יעקב", "אמר", "רבי", "יוחנן", "חלוק", "היה", "רבי", "ישמעאל", "אף", "בחנוק"]

abbrev agreesWithBenNannas (strangled reportedDisagreement : Bool) : Bool := strangled && !reportedDisagreement

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 6).take 2 = ["רבי", "ישמעאל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 14).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 8 = ["איבעיא", "להו", "בחנוק", "מה", "לי", "אמר", "רבי", "ישמעאל"]) ∧
    (agreesWithBenNannas false r = false ∧ agreesWithBenNannas true false = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 16).take 6 = ["חלוק", "היה", "רבי", "ישמעאל", "אף", "בחנוק"]) ∧
    (agreesWithBenNannas true true = false ∧ agreesWithBenNannas s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RabbiYishmaelAndTheStrangledDebtor
