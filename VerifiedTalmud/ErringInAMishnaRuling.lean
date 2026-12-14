import VerifiedTalmud.Catalog
/-! 84b:3–4. The first flag marks an error in a matter stated in the Mishna, the second Reish Lakish’s view. Rabbi Yoḥanan objected: you treated it as Torah law. One holds that an error in a matter of the Mishna is reversed; the other, Rabbi Yoḥanan, that it is not. -/
namespace Talmud.ErringInAMishnaRuling
open Catalog

def paragraph3 : List String := ["דון", "דייני", "כר'", "טרפון", "ואהדריה", "ר\"ל", "לעובדא", "מינייהו", "אמר", "ליה", "רבי", "יוחנן", "עשית", "כשל", "תורה"]
def paragraph4 : List String := ["לימא", "בהא", "קמיפלגי", "דמ\"ס", "טעה", "בדבר", "משנה", "חוזר", "ומר", "סבר", "טעה", "בדבר", "משנה", "אינו", "חוזר"]

def words : List String := paragraph3 ++ paragraph4
abbrev revoked (erredInMishnah byReishLakish : Bool) := erredInMishnah && byReishLakish

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tarfon» then decide ((words.drop 2).take 2 = ["כר'", "טרפון"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 4).take 2 = ["ואהדריה", "ר\"ל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 8).take 4 = ["אמר", "ליה", "רבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-tarfon» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 12).take 3 = ["עשית", "כשל", "תורה"]) ∧
    (revoked true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e r : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 23).take 7 = ["ומר", "סבר", "טעה", "בדבר", "משנה", "אינו", "חוזר"]) ∧
    (revoked e false = false ∧ revoked false r = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases r <;> decide

end Talmud.ErringInAMishnaRuling
