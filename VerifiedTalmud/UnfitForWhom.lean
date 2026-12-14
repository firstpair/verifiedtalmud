import VerifiedTalmud.Catalog
/-! 44b:8–9. The first flag says the bar in question is from the priesthood. The passage rejects the idea that relations bar her from the congregation. Rabbi Akiva says the child of such a union is a mamzer, so the clause must mean the congregation. -/
namespace Talmud.UnfitForWhom
open Catalog

def paragraph8 : List String := ["הכי", "נמי", "מסתברא", "דקתני", "רישא", "היא", "פסולה", "וולדה", "פסול", "היא", "פסולה", "למאן", "אילימא", "לקהל", "משום", "דזניא", "אפסלה", "ליה", "לקהל", "אלא", "לאו", "לכהונה"]
def paragraph9 : List String := ["וולדה", "פסול", "למאן", "אילימא", "לכהונה", "הא", "לקהל", "כשר", "האמר", "רבי", "עקיבא", "הולד", "ממזר", "אלא", "פשיטא", "לקהל"]

def words : List String := paragraph8 ++ paragraph9
abbrev womanBarred (fromPriesthood byRelations : Bool) := fromPriesthood && byRelations
abbrev childBarredFromCongregation (akivaRule forbiddenUnion : Bool) := akivaRule && forbiddenUnion

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 30).take 3 = ["האמר", "רבי", "עקיבא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 14).take 5 = ["משום", "דזניא", "אפסלה", "ליה", "לקהל"]) ∧
    (womanBarred false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 30).take 5 = ["האמר", "רבי", "עקיבא", "הולד", "ממזר"]) ∧
    (childBarredFromCongregation true f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.UnfitForWhom
