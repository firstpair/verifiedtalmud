import VerifiedTalmud.Catalog
/-! 14a:2. The original list consists of five distinct individuals. Appending Nehemiah gives six distinct people and leaves the ordaining teacher outside both lists. Only Nehemiah belongs to the extended list without belonging to the original group. Order and membership of the first five are preserved. -/
namespace Talmud.YehudaBenBavaAndTheAdditionalElder
open Catalog

def words : List String := ["מה", "עשה", "יהודה", "בן", "בבא", "הלך", "וישב", "לו", "בין", "שני", "הרים", "גדולים", "ובין", "שתי", "עיירות", "גדולות", "ובין", "שני", "תחומי", "שבת", "בין", "אושא", "לשפרעם", "וסמך", "שם", "חמשה", "זקנים", "ואלו", "הן", "ר\"מ", "ור'", "יהודה", "ור'", "שמעון", "ור'", "יוסי", "ור'", "אלעזר", "בן", "שמוע", "רב", "אויא", "מוסיף", "אף", "ר'", "נחמיה"]

def initial := [«rabbi-meir», «rabbi-yehudah-b-ilai», «shimon-bar-yochai», «rabbi-yose-b-chalafta», «rabbi-elazar-b-shamua»]
def longer := initial ++ [«rabbi-nehemiyah»]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-bava» then decide ((words.drop 2).take 3 = ["יהודה", "בן", "בבא"]) else
  if p = «rabbi-meir» then decide ((words.drop 29).take 1 = ["ר\"מ"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 31).take 3 = ["יהודה", "ור'", "שמעון"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 33).take 1 = ["שמעון"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 35).take 1 = ["יוסי"]) else
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 37).take 3 = ["אלעזר", "בן", "שמוע"]) else
  if p = «rabbi-nehemiyah» then decide ((words.drop 45).take 1 = ["נחמיה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-bava» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-elazar-b-shamua» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 23).take 4 = ["וסמך", "שם", "חמשה", "זקנים"] ∧
     (words.drop 27).take 2 = ["ואלו", "הן"] ∧
     (words.drop 42).take 4 = ["מוסיף", "אף", "ר'", "נחמיה"]) ∧
    (initial.length = 5 ∧ longer.length = 6 ∧ longer.Nodup ∧ «rabbi-yehudah-b-bava» ∉ longer) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Person) :
    (inPassage «rabbi-yehudah-b-bava» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-elazar-b-shamua» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 29).take 3 = ["ר\"מ", "ור'", "יהודה"] ∧
     (words.drop 37).take 3 = ["אלעזר", "בן", "שמוע"] ∧
     (words.drop 43).take 3 = ["אף", "ר'", "נחמיה"]) ∧
    (longer.take 5 = initial ∧ (p ∈ longer ∧ p ∉ initial ↔ p = «rabbi-nehemiyah»)) := by
  refine ⟨by decide, ?_⟩
  have h : «rabbi-nehemiyah» ∉ initial := by decide
  constructor
  · decide
  · simp only [longer, List.mem_append, List.mem_singleton]; grind

end Talmud.YehudaBenBavaAndTheAdditionalElder
