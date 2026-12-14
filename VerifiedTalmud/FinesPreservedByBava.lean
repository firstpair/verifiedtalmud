import VerifiedTalmud.Catalog
/-! 8b:12. A true flag records the act of Rabbi Yehuda ben Bava. The objection notes that the laws could still be studied. The model makes adjudication depend on ordination alone. -/
namespace Talmud.FinesPreservedByBava
open Catalog

def words : List String := ["למאי", "הלכתא", "א\"ר", "יצחק", "בר", "אבדימי", "לומר", "שלא", "דנו", "דיני", "קנסות", "דיני", "קנסות", "סלקא", "דעתך", "והאמר", "רב", "יהודה", "אמר", "רב", "ברם", "זכור", "אותו", "האיש", "לטוב", "ורבי", "יהודה", "בן", "בבא", "שמו", "שאלמלא", "הוא", "נשתכחו", "דיני", "קנסות", "מישראל", "נשתכחו", "לגרסינהו"]

abbrev forgotten (bava : Bool) := !bava
abbrev adjudicated (ordained studied : Bool) := ordained && (studied || !studied)

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-avudimi» then decide ((words.drop 3).take 3 = ["יצחק", "בר", "אבדימי"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 16).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 18).take 3 = ["אמר", "רב", "ברם"]) else
  if p = «rabbi-yehudah-b-bava» then decide ((words.drop 26).take 3 = ["יהודה", "בן", "בבא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-yitzhak-b-avudimi» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yehudah-b-bava» = true ∧
     (words.drop 30).take 6 = ["שאלמלא", "הוא", "נשתכחו", "דיני", "קנסות", "מישראל"]) ∧
    (forgotten b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (o s : Bool) :
    (inPassage «rav-yitzhak-b-avudimi» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yehudah-b-bava» = true ∧
     (words.drop 36).take 2 = ["נשתכחו", "לגרסינהו"]) ∧
    (adjudicated o s = adjudicated o (!s)) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases s <;> decide

end Talmud.FinesPreservedByBava
