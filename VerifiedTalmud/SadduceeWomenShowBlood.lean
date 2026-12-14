import VerifiedTalmud.Catalog
/-! 33b:20–21. Rabbi Yose reports a single exception among the women of his neighborhood. True records proposing the case of a Sadducee who keeps the rules of purity. Rava rejects it. -/
namespace Talmud.SadduceeWomenShowBlood
open Catalog

def paragraph20 : List String := ["אמר", "רבי", "יוסי", "בקיאין", "אנו", "בהן", "יותר", "מן", "הכל", "והן", "מראות", "דם", "לחכמים", "חוץ", "מאשה", "אחת", "שהיתה", "בשכונתינו", "שלא", "הראת", "דם", "לחכמים", "ומתה"]
def paragraph21 : List String := ["ותיפוק", "ליה", "משום", "צנורא", "דעם", "הארץ", "אמר", "אביי", "בצדוקי", "חבר", "אמר", "רבא", "צדוקי", "חבר", "בועל", "נדה", "משוית", "ליה", "אלא", "אמר", "רבא"]

def words : List String := paragraph20 ++ paragraph21
abbrev accepts (p : Person) : Option Bool := if p = «abaye» then some true else if p = «rava» then some false else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 2).take 1 = ["יוסי"]) else
  if p = «abaye» then decide ((words.drop 30).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 34).take 1 = ["רבא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 13).take 3 = ["חוץ", "מאשה", "אחת"]) ∧
    (1 ≤ n → (n - 1) + 1 = n) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 29).take 4 = ["אמר", "אביי", "בצדוקי", "חבר"] ∧
     (words.drop 35).take 6 = ["צדוקי", "חבר", "בועל", "נדה", "משוית", "ליה"]) ∧
    (accepts «abaye» = some true ∧ accepts «rava» = some false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SadduceeWomenShowBlood
