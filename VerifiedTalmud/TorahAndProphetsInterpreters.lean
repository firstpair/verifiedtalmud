import VerifiedTalmud.Catalog
/-! 3a:4. The account gives Onkelos two teachers for the Torah and Jonathan ben Uzziel three for the Prophets. None of the three names associated with the Prophets occurs in the Torah pair. -/
namespace Talmud.TorahAndProphetsInterpreters
open Catalog

def words : List String := ["וא\"ר", "ירמיה", "ואיתימא", "רבי", "חייא", "בר", "אבא", "תרגום", "של", "תורה", "אונקלוס", "הגר", "אמרו", "מפי", "ר'", "אליעזר", "ור'", "יהושע", "תרגום", "של", "נביאים", "יונתן", "בן", "עוזיאל", "אמרו", "מפי", "חגי", "זכריה", "ומלאכי", "ונזדעזעה", "ארץ", "ישראל", "ארבע", "מאות", "פרסה", "על", "ארבע", "מאות", "פרסה", "יצתה", "בת", "קול", "ואמרה", "מי", "הוא", "זה", "שגילה", "סתריי", "לבני", "אדם"]

def teachers (p : Person) : List Person := if p = «onkelos» then [«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] else if p = «rabbi-yonatan-b-uziel» then [«haggai»,«zechariah»,«malachi»] else []

def inPassage (p : Person) : Bool :=
  if p = «onkelos» then decide ((words.drop 10).take 1 = ["אונקלוס"]) else
  if p = «rabbi-yonatan-b-uziel» then decide ((words.drop 21).take 3 = ["יונתן", "בן", "עוזיאל"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 15).take 1 = ["אליעזר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 17).take 1 = ["יהושע"]) else
  if p = «haggai» then decide ((words.drop 26).take 1 = ["חגי"]) else
  if p = «zechariah» then decide ((words.drop 27).take 1 = ["זכריה"]) else
  if p = «malachi» then decide ((words.drop 28).take 1 = ["ומלאכי"]) else
  false

theorem textualCase  :
    (inPassage «onkelos» = true ∧
     inPassage «rabbi-yonatan-b-uziel» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «haggai» = true ∧
     inPassage «zechariah» = true ∧
     inPassage «malachi» = true ∧
     (words.drop 7).take 6 = ["תרגום", "של", "תורה", "אונקלוס", "הגר", "אמרו"] ∧
     (words.drop 18).take 7 = ["תרגום", "של", "נביאים", "יונתן", "בן", "עוזיאל", "אמרו"]) ∧
    ((teachers «onkelos»).length + 1 = (teachers «rabbi-yonatan-b-uziel»).length ∧ (teachers «onkelos»).length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Person) :
    (inPassage «onkelos» = true ∧
     inPassage «rabbi-yonatan-b-uziel» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «haggai» = true ∧
     inPassage «zechariah» = true ∧
     inPassage «malachi» = true ∧
     (words.drop 13).take 5 = ["מפי", "ר'", "אליעזר", "ור'", "יהושע"] ∧
     (words.drop 25).take 4 = ["מפי", "חגי", "זכריה", "ומלאכי"]) ∧
    (p ∈ teachers «onkelos» → p ∉ teachers «rabbi-yonatan-b-uziel») := by
  refine ⟨by decide, ?_⟩
  change p ∈ [«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] → p ∉ [«haggai»,«zechariah»,«malachi»]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro (rfl|rfl) <;> decide

end Talmud.TorahAndProphetsInterpreters
