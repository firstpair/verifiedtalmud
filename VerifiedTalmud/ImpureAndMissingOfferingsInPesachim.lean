import VerifiedTalmud.Catalog
/-! 78b:3. With the act already performed, distinguish impurity of an extant item from loss or destruction. The latter two conditions each prevent applying the specific concession. In the cases Rabbi Yose assigns to Rabbi Eliezer after the fact, changing the impurity flag alone cannot affect Rabbi Yehoshua’s concession. These are exactly the cases of loss or burning in the comparison. -/
namespace Talmud.ImpureAndMissingOfferingsInPesachim
open Catalog

def words : List String := ["הא", "בטומאה", "הא", "באבוד", "ושרוף", "כי", "קתני", "מודה", "רבי", "יהושע", "שאם", "זרק", "הורצה", "בנטמא", "אבל", "באבוד", "ושרוף", "לא", "כי", "קאמר", "ר'", "יוסי", "רואה", "אני", "את", "דברי", "ר\"א", "בדיעבד", "באבוד", "ושרוף:"]

def accepted (impure lost burnt : Bool) := impure && !(lost || burnt)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 9).take 1 = ["יהושע"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 21).take 1 = ["יוסי"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 26).take 1 = ["ר\"א"]) else
  false

theorem textualCase (i l b : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 7).take 11 = ["מודה", "רבי", "יהושע", "שאם", "זרק", "הורצה", "בנטמא", "אבל", "באבוד", "ושרוף", "לא"]) ∧
    (accepted i l b = true ↔ i = true ∧ l = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases l <;> cases b <;> decide

theorem consequence (l b : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 22).take 8 = ["רואה", "אני", "את", "דברי", "ר\"א", "בדיעבד", "באבוד", "ושרוף:"]) ∧
    (accepted true l b = accepted false l b ↔ l = true ∨ b = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases b <;> decide

end Talmud.ImpureAndMissingOfferingsInPesachim
