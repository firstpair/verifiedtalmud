import VerifiedTalmud.Catalog
/-! 10a:1–3. The first flag selects Rabbi Yonatan’s reading; the second says both parties are adults. The first Sage reads “both of them shall die” as applying only when they are equal. He is named ר׳ אושעיא in this text and is left unnamed, since the parallel sources pair Rabbi Yonatan with Rabbi Yoshiya. Rabbi Yonatan reads “the man who lay with her alone shall die” as making the man liable even when the woman is not his equal. -/
namespace Talmud.BothOfThemOrTheManAlone
open Catalog

def paragraph1 : List String := ["אמר", "רבי", "זירא", "מודה", "רבי", "לענין", "קנס", "דכולהו", "משלמי", "מאי", "שנא", "מקטלא", "שאני", "התם", "דאמר", "קרא", "(דברים", "כב,", "כה)", "ומת", "האיש", "אשר", "שכב", "עמה", "לבדו"]
def paragraph2 : List String := ["ורבנן", "האי", "לבדו", "מאי", "עבדי", "ליה", "מיבעי", "להו", "לכדתני'", "(דברים", "כב,", "כב)", "ומתו", "גם", "שניהם", "עד", "שיהיו", "שוין", "כאחד", "דברי", "ר'", "אושעיא", "רבי", "יונתן", "אומר", "ומת", "האיש", "אשר", "שכב", "עמה", "לבדו"]
def paragraph3 : List String := ["ורבי", "יוחנן", "האי", "סברא", "מנא", "ליה", "אם", "כן", "נכתוב", "קרא", "בעולת", "איש", "מאי", "בעולת", "בעל", "ש\"מ", "תרתי:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev manExecuted (yonatanView bothAdults : Bool) : Bool := yonatanView || bothAdults

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 4 = ["אמר", "רבי", "זירא", "מודה"]) else
  if p = «rabi» then decide ((words.drop 3).take 3 = ["מודה", "רבי", "לענין"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 47).take 4 = ["רבי", "יונתן", "אומר", "ומת"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 56).take 3 = ["ורבי", "יוחנן", "האי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 40).take 4 = ["עד", "שיהיו", "שוין", "כאחד"]) ∧
    (manExecuted false b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 47).take 5 = ["רבי", "יונתן", "אומר", "ומת", "האיש"]) ∧
    (manExecuted true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BothOfThemOrTheManAlone
