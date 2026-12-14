import VerifiedTalmud.Catalog
/-! 2b:23–24. Code 1 marks the statement that the Seers, the prophets, said the final forms of mem, nun, tzadi, peh and kaf. The Gemara gives it to Rabbi Yirmeya, or as some say to Rabbi Ḥiyya bar Abba, so both attributions receive the code. The flag marks a time after the commandments were given at Sinai; from then on a prophet may not innovate, so prophets could not have introduced new letter forms. Rav Ḥisda adds that the mem and samekh of the tablets already existed. -/
namespace Talmud.FinalLettersAndTheSeers
open Catalog

def paragraph23 : List String := ["ואמר", "רבי", "ירמיה", "ואיתימא", "רבי", "חייא", "בר", "אבא", "מנצפ\"ך", "צופים", "אמרום"]
def paragraph24 : List String := ["ותסברא", "והכתיב", "(ויקרא", "כז,", "לד)", "אלה", "המצות", "שאין", "נביא", "רשאי", "לחדש", "דבר", "מעתה", "ועוד", "האמר", "רב", "חסדא", "מ\"ם", "וסמ\"ך", "שבלוחות"]

def words : List String := paragraph23 ++ paragraph24
abbrev finalFormsBy (p : Person) : Nat := if p = «rabbi-yirmeyah» then 1 else if p = «rabbi-chiyya-b-abba» then 1 else 0
abbrev prophetMayInnovate (afterSinai : Bool) : Bool := !afterSinai

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 1).take 2 = ["רבי", "ירמיה"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 4).take 4 = ["רבי", "חייא", "בר", "אבא"]) else
  if p = «rav-chisda» then decide ((words.drop 26).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 9).take 2 = ["צופים", "אמרום"]) ∧
    (finalFormsBy «rabbi-yirmeyah» = 1 ∧ finalFormsBy «rabbi-chiyya-b-abba» = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 18).take 6 = ["שאין", "נביא", "רשאי", "לחדש", "דבר", "מעתה"]) ∧
    (prophetMayInnovate true = false ∧ prophetMayInnovate false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FinalLettersAndTheSeers
