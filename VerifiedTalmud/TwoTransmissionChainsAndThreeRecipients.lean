import VerifiedTalmud.Catalog
/-! 75b:3–4. Rabba gives the first case and Shmuel bar Nahmani gives three. Both cite Yohanan. Reuse Isaiah for the righteous, then Jeremiah and Ezekiel. Elazar’s subsequent statement about holiness is separate. -/
namespace Talmud.TwoTransmissionChainsAndThreeRecipients
open Catalog

def paragraph3 : List String := ["ואמר", "רבה", "א\"ר", "יוחנן", "עתידין", "צדיקים", "שנקראין", "על", "שמו", "של", "הקב\"ה", "שנאמר", "(ישעיהו", "מג,", "ז)", "כל", "הנקרא", "בשמי", "ולכבודי", "בראתיו", "יצרתיו", "אף", "עשיתיו", "(וא\"ר)", "שמואל", "בר", "נחמני", "א\"ר", "יוחנן", "ג'", "נקראו", "על", "שמו", "של", "הקב\"ה", "ואלו", "הן", "צדיקים", "ומשיח", "וירושלים"]
def paragraph4 : List String := ["צדיקים", "הא", "דאמרן", "משיח", "דכתיב", "(ירמיהו", "כג,", "ו)", "וזה", "שמו", "אשר", "יקראו", "ה'", "צדקנו", "ירושלים", "דכתיב", "(יחזקאל", "מח,", "לה)", "סביב", "שמונה", "עשר", "אלף", "ושם", "העיר", "מיום", "ה'", "שמה", "אל", "תקרי", "שמה", "אלא", "שמה", "א\"ר", "אלעזר", "עתידין", "צדיקים", "שאומרים", "לפניהן", "קדוש", "כדרך", "שאומרים", "לפני", "הקב\"ה", "שנאמר", "(ישעיהו", "ד,", "ג)", "והיה", "הנשאר", "בציון", "והנותר", "בירושלים", "קדוש", "יאמר", "לו"]

def words : List String := paragraph3 ++ paragraph4
abbrev reports := [(«rabbah-b-nachmani»,«rabbi-yochanan-b-napacha»),(«rabbi-shmuel-b-nahmani»,«rabbi-yochanan-b-napacha»)]
inductive Recipient where | righteous | messiah | city deriving DecidableEq
abbrev evidence := [(Recipient.righteous,«isaiah»),(.messiah,«jeremiah»),(.city,«ezekiel»)]
abbrev furtherTeacher := «rabbi-elazar-b-pedat»

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 1).take 1 = ["רבה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 1 = ["יוחנן"]) else
  if p = «isaiah» then decide ((words.drop 12).take 1 = ["(ישעיהו"]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 24).take 3 = ["שמואל", "בר", "נחמני"]) else
  if p = «jeremiah» then decide ((words.drop 45).take 1 = ["(ירמיהו"]) else
  if p = «ezekiel» then decide ((words.drop 56).take 1 = ["(יחזקאל"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 74).take 1 = ["אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «isaiah» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «jeremiah» = true ∧
     inPassage «ezekiel» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 4 = ["ואמר", "רבה", "א\"ר", "יוחנן"] ∧
     (words.drop 24).take 5 = ["שמואל", "בר", "נחמני", "א\"ר", "יוחנן"] ∧
     (words.drop 37).take 3 = ["צדיקים", "ומשיח", "וירושלים"]) ∧
    ((reports.map Prod.fst).Nodup ∧ reports.map Prod.snd = [«rabbi-yochanan-b-napacha»,«rabbi-yochanan-b-napacha»] ∧ evidence.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «isaiah» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «jeremiah» = true ∧
     inPassage «ezekiel» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 40).take 3 = ["צדיקים", "הא", "דאמרן"] ∧
     (words.drop 43).take 2 = ["משיח", "דכתיב"] ∧
     (words.drop 54).take 2 = ["ירושלים", "דכתיב"] ∧
     (words.drop 73).take 4 = ["א\"ר", "אלעזר", "עתידין", "צדיקים"]) ∧
    ((evidence.map Prod.fst).Nodup ∧ evidence.map Prod.snd = [«isaiah»,«jeremiah»,«ezekiel»] ∧ furtherTeacher ≠ «rabbi-yochanan-b-napacha») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoTransmissionChainsAndThreeRecipients
