import VerifiedTalmud.Catalog
/-! 54b:23. The flags mark that one prolongs his prayer and that he expects it to be answered. The baraita counts prolonging as a virtue. Same flags. Rabbi Ḥiyya bar Abba, citing Rabbi Yoḥanan, warns against prolonging prayer while expecting its fulfilment, so that case is no virtue. -/
namespace Talmud.ProlongingPrayerAVirtue
open Catalog

def words : List String := ["והמאריך", "בתפלתו", "מעליותא", "היא", "והאמר", "רבי", "חייא", "בר", "אבא", "א\"ר", "יוחנן"]

abbrev virtue (prolongs expectsAnswer : Bool) : Bool := prolongs && !expectsAnswer

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 6).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 1 = ["יוחנן"]) else
  false

theorem textualCase (p e : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 4 = ["והמאריך", "בתפלתו", "מעליותא", "היא"]) ∧
    (virtue p e = true → p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases e <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 5 = ["והאמר", "רבי", "חייא", "בר", "אבא"]) ∧
    (virtue p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ProlongingPrayerAVirtue
