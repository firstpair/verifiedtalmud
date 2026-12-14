import VerifiedTalmud.Catalog
/-! 7a:19–20. The first flag marks the new collection of shekels; old funds fulfill the obligation but miss the mitzva. The second flag is handing it over to the community; without that, a private gift is not a communal offering. -/
namespace Talmud.NewShekelsForTheFirstOfNisan
open Catalog

def paragraph19 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "קרבנות", "צבור", "הבאין", "באחד", "בניסן", "מצוה", "להביא", "מן", "החדש", "ואם", "הביא", "מן", "הישן", "יצא", "אלא", "שחיסר", "מצוה"]
def paragraph20 : List String := ["תנ\"ה", "קרבנות", "צבור", "הבאין", "באחד", "בניסן", "מצוה", "להביא", "מן", "החדש", "ואם", "הביא", "מן", "הישן", "יצא", "אלא", "שחיסר", "מצוה", "ויחיד", "שהתנדב", "משלו", "כשרין", "בלבד", "שימסרם", "לצבור"]

def words : List String := paragraph19 ++ paragraph20
abbrev valid (communalFund handedToCommunity : Bool) := communalFund || handedToCommunity
abbrev mitzvaComplete (newFund isValid : Bool) := newFund && isValid

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["שמואל"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 6 = ["אמר", "רב", "יהודה", "אמר", "שמואל", "קרבנות"]) ∧
    (mitzvaComplete false true = false ∧ mitzvaComplete true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 40).take 7 = ["ויחיד", "שהתנדב", "משלו", "כשרין", "בלבד", "שימסרם", "לצבור"]) ∧
    (valid false h = h ∧ valid true h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.NewShekelsForTheFirstOfNisan
