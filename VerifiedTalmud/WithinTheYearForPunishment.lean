import VerifiedTalmud.Catalog
/-! 45b:16–17. The question concerns punishments. Rabbi Ḥanina beside Rav is taken as Rabbi Ḥanina bar Ḥama. Rav Naḥman bar Yitzḥak gives a verse as a mnemonic for the two pairs. -/
namespace Talmud.WithinTheYearForPunishment
open Catalog

def paragraph16 : List String := ["אלא", "לעונשין", "מאי", "רב", "ור'", "חנינא", "דאמרי", "תרווייהו", "תוך", "זמן", "כלפני", "זמן", "ר'", "יוחנן", "ור'", "יהושע", "בן", "לוי", "דאמרי", "תרווייהו", "תוך", "זמן", "כלאחר", "זמן"]
def paragraph17 : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "וסימניך", "(רות", "ד,", "ז)", "וזאת", "לפנים", "בישראל"]

def words : List String := paragraph16 ++ paragraph17
abbrev likeBefore (p : Person) : Bool := decide (p = «rav» ∨ p = «rabbi-chanina-b-chama»)
abbrev likeAfter (p : Person) : Bool := decide (p = «rabbi-yochanan-b-napacha» ∨ p = «rabbi-yehoshua-b-levi»)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 3).take 1 = ["רב"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 5).take 1 = ["חנינא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 13).take 1 = ["יוחנן"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 15).take 3 = ["יהושע", "בן", "לוי"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 26).take 3 = ["נחמן", "בר", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 3).take 9 = ["רב", "ור'", "חנינא", "דאמרי", "תרווייהו", "תוך", "זמן", "כלפני", "זמן"]) ∧
    (likeBefore «rav» = true ∧ likeBefore «rabbi-chanina-b-chama» = true ∧ likeBefore «rabbi-yochanan-b-napacha» = false ∧ likeBefore «rabbi-yehoshua-b-levi» = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 20).take 4 = ["תוך", "זמן", "כלאחר", "זמן"] ∧
     (words.drop 29).take 1 = ["וסימניך"]) ∧
    (likeAfter «rabbi-yochanan-b-napacha» = true ∧ likeAfter «rabbi-yehoshua-b-levi» = true ∧ likeAfter «rav» = false ∧ likeAfter «rabbi-chanina-b-chama» = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WithinTheYearForPunishment
