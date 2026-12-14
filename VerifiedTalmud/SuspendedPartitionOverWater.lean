import VerifiedTalmud.Catalog
/-! 86b:3–4. A true flag means the partition hangs over water. Rabbi Yose permits on dry land as well; Rabbi Yoḥanan, as reported by Rabba bar bar Ḥana, says Rabbi Yehuda follows him. -/
namespace Talmud.SuspendedPartitionOverWater
open Catalog

def paragraph3 : List String := ["תחת", "קורה", "מיהא", "הא", "עריבי", "מיא", "אלא", "משום", "דקל", "הוא", "שהקילו", "חכמים", "במים", "כדבעא", "מיניה", "רבי", "טבלא", "מרב", "מחיצה", "תלויה", "מהו", "שתתיר", "בחורבה", "א\"ל", "אין", "מחיצה", "תלויה", "מתרת", "אלא", "במים", "קל", "הוא", "שהקילו", "חכמים", "במים:"]
def paragraph4 : List String := ["א\"ר", "יהודה", "לא", "תהא", "מחיצה:", "אמר", "רבה", "בר", "בר", "חנה", "אמר", "רבי", "יוחנן", "ר'", "יהודה", "בשיטת", "ר'", "יוסי", "אמרה", "דאמר", "מחיצה", "תלויה", "מתרת", "אפילו", "ביבשה"]

def words : List String := paragraph3 ++ paragraph4
abbrev permits (water : Bool) := water
abbrev permitsYose (water : Bool) := water || !water

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tavla» then decide ((words.drop 16).take 1 = ["טבלא"]) else
  if p = «rav» then decide ((words.drop 17).take 1 = ["מרב"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 41).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 47).take 1 = ["יוחנן"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 36).take 1 = ["יהודה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 52).take 1 = ["יוסי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-tavla» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 24).take 6 = ["אין", "מחיצה", "תלויה", "מתרת", "אלא", "במים"]) ∧
    (permits w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-tavla» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 55).take 5 = ["מחיצה", "תלויה", "מתרת", "אפילו", "ביבשה"]) ∧
    (permitsYose w = permits w ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.SuspendedPartitionOverWater
