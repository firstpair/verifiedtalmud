import VerifiedTalmud.Catalog
/-! 117b:8. First flag: this is the kiddush; second: it is for Shabbat day. He requires the exodus to be mentioned in it. First flag: “remember the day” is written of Passover (Deuteronomy 16:3); second: “remember the day” is written of Shabbat (Exodus 20:7). The shared words link the two. -/
namespace Talmud.ExodusInTheShabbatKiddush
open Catalog

def words : List String := ["אמר", "רב", "אחא", "בר", "יעקב", "וצריך", "שיזכיר", "יציאת", "מצרים", "בקידוש", "היום", "כתיב", "הכא", "(דברים", "טז,", "ג)", "למען", "תזכור", "את", "יום", "וכתיב", "התם", "(שמות", "כ,", "ז)", "זכור", "את", "יום", "השבת", "לקדשו"]

abbrev mentionExodus (kiddush shabbatDay : Bool) : Bool := kiddush && shabbatDay
abbrev analogy (dayHere dayThere : Bool) : Bool := dayHere && dayThere

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yaakov» then decide ((words.drop 1).take 4 = ["רב", "אחא", "בר", "יעקב"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 5).take 6 = ["וצריך", "שיזכיר", "יציאת", "מצרים", "בקידוש", "היום"]) ∧
    (mentionExodus true true = true ∧ mentionExodus false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 25).take 5 = ["זכור", "את", "יום", "השבת", "לקדשו"]) ∧
    (analogy true true = true ∧ analogy true false = false ∧ analogy false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ExodusInTheShabbatKiddush
