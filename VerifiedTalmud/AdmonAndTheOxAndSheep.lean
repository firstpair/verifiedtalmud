import VerifiedTalmud.Catalog
/-! 40b:11–13. The flags mark that he admitted part of what was claimed and that he denied the rest. Claimed an ox and admitted a sheep, he is exempt; claimed an ox and a sheep and admitted one, he is liable. The flags mark Rabban Gamliel’s view and an admission of the same kind as the claim. On his view the first clause (ox claimed, sheep admitted) would also require an oath, so the baraita is assigned to Admon. -/
namespace Talmud.AdmonAndTheOxAndSheep
open Catalog

def paragraph11 : List String := ["איתיביה", "ר'", "אבא", "בר", "ממל", "לר'", "חייא", "בר", "אבא", "טענו", "שור", "והודה", "לו", "בשה", "שה", "והודה", "לו", "בשור", "פטור", "טענו", "בשור", "ושה", "והודה", "לו", "באחד", "מהן", "חייב"]
def paragraph12 : List String := ["א\"ל", "הא", "מני", "רבן", "גמליאל", "היא", "אי", "רבן", "גמליאל", "אפילו", "רישא", "נמי"]
def paragraph13 : List String := ["אלא", "הא", "מני", "אדמון", "היא", "ולא", "דחויי", "מדחינא", "לך", "אלא", "תלמוד", "ערוך", "הוא", "בפיו", "של", "ר'", "יוחנן", "הא", "מני", "אדמון", "היא"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev partialAdmission (admittedClaimedKind deniedRest : Bool) : Bool := admittedClaimedKind && deniedRest
abbrev gamlielOath (gamlielView sameKind : Bool) : Bool := gamlielView || sameKind

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-rebbi-mamal» then decide ((words.drop 0).take 5 = ["איתיביה", "ר'", "אבא", "בר", "ממל"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 5).take 4 = ["לר'", "חייא", "בר", "אבא"]) else
  if p = «rabban-gamliel» then decide ((words.drop 33).take 4 = ["אי", "רבן", "גמליאל", "אפילו"]) else
  if p = «admon» then decide ((words.drop 39).take 4 = ["אלא", "הא", "מני", "אדמון"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 52).take 4 = ["בפיו", "של", "ר'", "יוחנן"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabban-gamliel» = true ∧
     inPassage «admon» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 19).take 8 = ["טענו", "בשור", "ושה", "והודה", "לו", "באחד", "מהן", "חייב"]) ∧
    (partialAdmission false d = false ∧ partialAdmission true true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (s : Bool) :
    (inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabban-gamliel» = true ∧
     inPassage «admon» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 33).take 6 = ["אי", "רבן", "גמליאל", "אפילו", "רישא", "נמי"]) ∧
    (gamlielOath true s = true ∧ gamlielOath false false = false ∧ gamlielOath false true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.AdmonAndTheOxAndSheep
