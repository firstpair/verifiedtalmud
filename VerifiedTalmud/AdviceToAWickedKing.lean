import VerifiedTalmud.Catalog
/-! 4a:7–8. The record stores the king whom Daniel advised. The statement is the basis of the question how Bava ben Buta could advise Herod. Either answer suffices: a slave is obligated in the commandments, or the Temple could not be built without the government. -/
namespace Talmud.AdviceToAWickedKing
open Catalog

def paragraph7 : List String := ["ובבא", "בר", "בוטא", "היכי", "עבד", "הכי", "והאמר", "רב", "יהודה", "אמר", "רב", "ואיתימא", "ר'", "יהושע", "בן", "לוי", "מפני", "מה", "נענש", "דניאל", "מפני", "שהשיא", "עצה", "לנבוכדנצר", "שנאמר", "(דניאל", "ד,", "כד)", "להן", "מלכא", "מלכי", "ישפר", "עלך", "וחטאיך", "בצדקה", "פרוק", "ועויתך", "במיחן", "עניין", "הן", "תהוי", "ארכא", "לשלותך", "וגו'", "וכתיב", "(דניאל", "ד,", "כה)", "כולא", "מטא", "על", "נבוכדנצר", "מלכא", "וכתיב", "ולקצת", "ירחין", "תרי", "עשר", "וגו'"]
def paragraph8 : List String := ["איבעית", "אימא", "שאני", "עבדא", "דאיחייב", "במצות", "ואיבעית", "אימא", "שאני", "בית", "המקדש", "דאי", "לא", "מלכות", "לא", "מתבני"]

def words : List String := paragraph7 ++ paragraph8
abbrev advised (p : Person) : Option Person := if p = «daniel» then some «nebuchadnezzar» else none
abbrev mayAdvise (obligatedInCommandments forTheTemple : Bool) := obligatedInCommandments || forTheTemple

def inPassage (p : Person) : Bool :=
  if p = «bava-b-buta» then decide ((words.drop 0).take 4 = ["ובבא", "בר", "בוטא", "היכי"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 6).take 5 = ["והאמר", "רב", "יהודה", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 8).take 4 = ["יהודה", "אמר", "רב", "ואיתימא"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 13).take 5 = ["יהושע", "בן", "לוי", "מפני", "מה"]) else
  if p = «daniel» then decide ((words.drop 18).take 2 = ["נענש", "דניאל"]) else
  if p = «nebuchadnezzar» then decide ((words.drop 22).take 2 = ["עצה", "לנבוכדנצר"]) else
  false

theorem textualCase  :
    (inPassage «bava-b-buta» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «daniel» = true ∧
     inPassage «nebuchadnezzar» = true ∧
     (words.drop 16).take 8 = ["מפני", "מה", "נענש", "דניאל", "מפני", "שהשיא", "עצה", "לנבוכדנצר"]) ∧
    (advised «daniel» = some «nebuchadnezzar») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «bava-b-buta» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «daniel» = true ∧
     inPassage «nebuchadnezzar» = true ∧
     (words.drop 61).take 4 = ["שאני", "עבדא", "דאיחייב", "במצות"] ∧
     (words.drop 67).take 3 = ["שאני", "בית", "המקדש"]) ∧
    (mayAdvise true t = true ∧ mayAdvise false true = true ∧ mayAdvise false false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.AdviceToAWickedKing
