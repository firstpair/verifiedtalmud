import VerifiedTalmud.Catalog
/-! 105a:2–4. The second flag records that the vow did not name the kind. Rabbi Elazar ben Azarya allows a turtledove or a pigeon, and Rabbi Yehuda does not dispute him; that is the difficulty. -/
namespace Talmud.FirstNamedInTheVerse
open Catalog

def paragraph2 : List String := ["מן", "הצאן", "יביא", "כבש", "הואיל", "ופתח", "בו", "הכתוב", "תחלה"]
def paragraph3 : List String := ["מן", "העוף", "יביא", "תורים", "הואיל", "ופתח", "בו", "הכתוב", "תחלה"]
def paragraph4 : List String := ["אלמה", "תנן", "הרי", "עלי", "עולה", "יביא", "כבש", "רבי", "אלעזר", "בן", "עזריה", "אומר", "תור", "או", "בן", "יונה", "ולא", "פליג", "רבי", "יהודה"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev mustBringFirst (ruleOfFirstMention unspecified : Bool) := ruleOfFirstMention && unspecified
abbrev options (ruleOfFirstMention : Bool) (kinds : Nat) : Nat := if ruleOfFirstMention then 1 else kinds

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 25).take 4 = ["רבי", "אלעזר", "בן", "עזריה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 36).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 9).take 8 = ["מן", "העוף", "יביא", "תורים", "הואיל", "ופתח", "בו", "הכתוב"]) ∧
    (mustBringFirst r true = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 30).take 6 = ["תור", "או", "בן", "יונה", "ולא", "פליג"]) ∧
    (options false 2 = 2 ∧ options true 2 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstNamedInTheVerse
