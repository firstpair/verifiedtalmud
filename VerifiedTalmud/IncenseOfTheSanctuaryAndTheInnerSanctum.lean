import VerifiedTalmud.Catalog
/-! 109b:10–12. The first flag marks the Yom Kippur incense of the inner sanctum; the second selects Rabbi Eliezer’s view that one is liable only for offering all of it outside. Rabbi Zeira’s difficulty with Rav’s statement prompts the discussion. One holds that “his handful” is exact, so only the whole amount counts. -/
namespace Talmud.IncenseOfTheSanctuaryAndTheInnerSanctum
open Catalog

def paragraph10 : List String := ["א\"ר", "זירא", "אי", "קשיא", "לי", "הא", "קשיא", "לי", "הא", "דאמר", "רב", "עלה", "בהא", "אפילו", "ר'", "אליעזר", "מודה", "דהא", "ר'", "אליעזר", "לאו", "הקטרה", "היא", "קאמר"]
def paragraph11 : List String := ["אמר", "רבה", "בהקטרה", "דהיכל", "דכולי", "עלמא", "לא", "פליגי"]
def paragraph12 : List String := ["כי", "פליגי", "בהקטרה", "דפנים", "דמר", "סבר", "(ויקרא", "טז,", "יב)", "מלא", "חפניו", "דוקא", "ומ\"ס", "מלא", "חפניו", "לאו", "דוקא"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev needsWhole (innerSanctum eliezerView : Bool) : Bool := innerSanctum && eliezerView

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 1).take 1 = ["זירא"]) else
  if p = «rav» then decide ((words.drop 10).take 1 = ["רב"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 15).take 1 = ["אליעזר"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 25).take 1 = ["רבה"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 26).take 6 = ["בהקטרה", "דהיכל", "דכולי", "עלמא", "לא", "פליגי"]) ∧
    (needsWhole false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 41).take 3 = ["מלא", "חפניו", "דוקא"]) ∧
    (needsWhole true e = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.IncenseOfTheSanctuaryAndTheInnerSanctum
