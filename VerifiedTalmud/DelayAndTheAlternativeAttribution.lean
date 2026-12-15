import VerifiedTalmud.Catalog
/-! 6a:4. The text gives Rabbi Yoḥanan and alternatively Rabbi Elazar. The list preserves alternatives rather than a joint statement. The proposed extension is rejected. For the two household roles in this question, the transgression belongs to the promisor alone. -/
namespace Talmud.DelayAndTheAlternativeAttribution
open Catalog

def words : List String := ["סד\"א", "הואיל", "וא\"ר", "יוחנן", "ואי", "תימא", "ר'", "אלעזר", "אין", "אשתו", "של", "אדם", "מתה", "אא\"כ", "מבקשין", "ממנו", "ממון", "ואין", "לו", "שנאמר", "(משלי", "כב,", "כז)", "אם", "אין", "לך", "לשלם", "למה", "יקח", "משכבך", "מתחתיך", "אימא", "בהאי", "עון", "דבל", "תאחר", "נמי", "אשתו", "מתה", "קמ\"ל"]

abbrev sources := [«rabbi-yochanan-b-napacha»,«rabbi-elazar-b-pedat»]
abbrev bearsDelay (promisor : Bool) (_unableToPay : Bool) := promisor

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 1 = ["יוחנן"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 6).take 2 = ["ר'", "אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 3).take 5 = ["יוחנן", "ואי", "תימא", "ר'", "אלעזר"]) ∧
    (sources.Nodup ∧ sources.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (u : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 31).take 9 = ["אימא", "בהאי", "עון", "דבל", "תאחר", "נמי", "אשתו", "מתה", "קמ\"ל"]) ∧
    (bearsDelay true u = true ∧ bearsDelay false u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.DelayAndTheAlternativeAttribution
