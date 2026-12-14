import VerifiedTalmud.Catalog
/-! 37a:1–3. Rabbi Elazar: Rabbi Yosei disputes even the first Mishnah. Rabbi Yoḥanan: he agrees there, since the bailee already paid. The first flag selects Rabbi Elazar’s reading, the second a bailee committed to pay. Rabbi Ḥiyya bar Abba reports Rabbi Yoḥanan: once he said he will pay, it counts as paid, so the statement is emended accordingly. -/
namespace Talmud.RabbiYoseAndTheDoublePaymentToTheBailee
open Catalog

def paragraph1 : List String := ["אף", "בראשונה", "הלכה", "כמותו", "או", "אין", "הלכה", "כמותו", "אמר", "ליה", "חלוק", "היה", "ר'", "יוסי", "אף", "בראשונה", "והלכה", "כמותו", "אף", "בראשונה"]
def paragraph2 : List String := ["אתמר", "נמי", "אמר", "ר'", "אלעזר", "חלוק", "היה", "ר'", "יוסי", "אף", "בראשונה", "והלכה", "כמותו", "אף", "בראשונה", "ור'", "יוחנן", "אמר", "מודה", "היה", "ר'", "יוסי", "בראשונה", "שכבר", "שילם"]
def paragraph3 : List String := ["שילם", "אין", "לא", "שילם", "לא", "והאמר", "ר'", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "לא", "שילם", "שילם", "ממש", "אלא", "כיון", "שאמר", "הריני", "משלם", "אע\"פ", "שלא", "שילם", "אימא", "מודה", "היה", "ר'", "יוסי", "בראשונה", "שכבר", "אמר", "הריני", "משלם:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev doubleToBailee (elazarReading committedToPay : Bool) := !elazarReading && committedToPay

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 24).take 1 = ["אלעזר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 13).take 1 = ["יוסי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 36).take 1 = ["יוחנן"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 52).take 3 = ["חייא", "בר", "אבא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 42).take 3 = ["בראשונה", "שכבר", "שילם"]) ∧
    (doubleToBailee false true = true ∧ doubleToBailee true c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 61).take 5 = ["אלא", "כיון", "שאמר", "הריני", "משלם"]) ∧
    (doubleToBailee false c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.RabbiYoseAndTheDoublePaymentToTheBailee
